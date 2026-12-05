module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22301.RateRegionOptimization
public import Papers.arxiv_2606_22301.WirtingerGradient
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Concrete Network Instantiations: SISO, Two-User MIMO MAC, and MIMO Wiretap Channel
Concrete linear Gaussian DAGs (`arXiv:2606.22301v1`), verified under standard Lean axioms: SISO,
two-user MIMO MAC (`ex:mac`, `sec:exp_rate_region`), and MIMO wiretap (`sec:exp_secrecy`).
## Formalization Notes: None. -/

public section
namespace Papers.arxiv_2606_22301
open TauCeti ParametricEdgeFactorization
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius InnerProductSpace Topology

private def uCast {m n : ℕ} (h : m = n) : (Σ _ : Unit, Fin m) ≃ Fin n :=
  ⟨fun u => Fin.cast h u.2, fun i => ⟨(), Fin.cast h.symm i⟩, fun ⟨(), _⟩ => rfl, fun _ => rfl⟩
private lemma beUnit {M K : ℕ} {d : Fin M → ℕ} (G : LinearGaussianDAG M K d) {y x : Fin M}
    {nY nX : ℕ} {hy : d y = nY} {hx : d x = nX} {Kyx : Matrix (Fin nY) (Fin nX) ℂ} (h :
    G.kBlock y x = Kyx.submatrix (Fin.cast hy) (Fin.cast hx)) : G.blockExtract (fun _ : Unit =>
    y) (fun _ : Unit => x) = Kyx.submatrix (uCast hy) (uCast hx) :=
  Matrix.ext fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ => by simp [G.blockExtract_apply, h, uCast]
private lemma beCT {M K : ℕ} {d : Fin M → ℕ} (G : LinearGaussianDAG M K d) {α β : Type*}
    (eA : α → Fin M) (eB : β → Fin M) : G.blockExtract eA eB = (G.blockExtract eB eA)ᴴ :=
  Matrix.ext fun _ _ => (G.blockExtract_apply _ _ _ _).trans (by
    rw [Matrix.conjTranspose_apply, G.blockExtract_apply, ← G.kBlock_conjTranspose]; rfl)
private lemma submSub {α β : Type*} {m n : ℕ} (r : α → Fin m) (c : β → Fin n) (A B : Matrix
    (Fin m) (Fin n) ℂ) : A.submatrix r c - B.submatrix r c = (A - B).submatrix r c := rfl
private lemma logDetHPD_condCov_unit {M K : ℕ} {d : Fin M → ℕ} (G : LinearGaussianDAG M K d)
    {y x : Fin M} {nY nX : ℕ} {hy : d y = nY} {hx : d x = nX} {Kyy : Matrix (Fin nY) (Fin nY) ℂ}
    {Kyx : Matrix (Fin nY) (Fin nX) ℂ} {Kxx : Matrix (Fin nX) (Fin nX) ℂ} (hyy : G.kBlock y y =
    Kyy.submatrix (Fin.cast hy) (Fin.cast hy)) (hyx : G.kBlock y x = Kyx.submatrix (Fin.cast hy)
    (Fin.cast hx)) (hxx : G.kBlock x x = Kxx.submatrix (Fin.cast hx) (Fin.cast hx)) :
    logDetHPD (G.condCov (fun _ : Unit => y) (fun _ : Unit => x)) =
      logDetHPD (Kyy - Kyx * Kxx⁻¹ * Kyxᴴ) := by
  rw [G.condCov_def, beCT G (fun _ => x) (fun _ => y), beUnit G hyy, beUnit G hyx, beUnit G hxx,
    Matrix.conjTranspose_submatrix, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, submSub]; simp [logDetHPD_def]
private lemma submCastMul {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} {hm : m₁ = m₂} {hk : k₁ = k₂} {hn : n₁ = n₂}
    (A : Matrix (Fin m₂) (Fin k₂) ℂ) (B : Matrix (Fin k₂) (Fin n₂) ℂ) : A.submatrix
    (Fin.cast hm) (Fin.cast hk) * B.submatrix (Fin.cast hk) (Fin.cast hn) = (A * B).submatrix
    (Fin.cast hm) (Fin.cast hn) := by subst hm hk hn; simp
private lemma mulInvMid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosDef) (B : Matrix (Fin n) (Fin m) ℂ) : (A * S) * S⁻¹ * (S * B) = A * S * B := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc S, Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit), Matrix.one_mul, Matrix.mul_assoc]
private lemma fromBlocksInv {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ} {D : Matrix (Fin d₂)
    (Fin d₂) ℂ} (hA : A.PosDef) (hD : D.PosDef) : (Matrix.fromBlocks A 0 0 D)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := Matrix.inv_eq_right_inv (by
  rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit,
    Matrix.mul_nonsing_inv D hD.det_pos.ne'.isUnit]; simp [Matrix.fromBlocks_one])
private lemma dagExt {M K : ℕ} {d : Fin M → ℕ} {G₁ G₂ : LinearGaussianDAG M K d} (hp : G₁.parents
    = G₂.parents) (hr : ∀ r₁ r₂ h₁ h₂, G₁.rootCov r₁ r₂ h₁ h₂ = G₂.rootCov r₁ r₂ h₁ h₂) (he :
    G₁.edgeMat = G₂.edgeMat) (hn : ∀ j hj, G₁.noiseCov j hj = G₂.noiseCov j hj) : G₁ = G₂ := by
  have hr' : G₁.rootCov = G₂.rootCov := by funext _ _ _ _; exact hr _ _ _ _
  have hn' : G₁.noiseCov = G₂.noiseCov := by funext _ _; exact hn _ _
  cases G₁; cases G₂; simp only at hp hr' he hn'; subst hp hr' he hn'; rfl
private lemma inj2 {M : Type*} (a b : M) (hab : a ≠ b) : Function.Injective (Sum.elim (fun _ :
    Unit => a) (Sum.elim (fun _ : Unit => b) Empty.elim)) := fun u v h => by
  rcases u with _ | (_ | e) <;> rcases v with _ | (_ | e') <;>
    first | exact e.elim | exact e'.elim | simp_all
private lemma inj3 {M : Type*} (a b c : M) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) : Function.Injective
    (Sum.elim (fun _ : Unit => a) (Sum.elim (fun _ : Unit => b) (fun _ : Unit => c))) :=
  fun u v hv => by rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp_all
private lemma globalCovPD_diag {M K : ℕ} {d : Fin M → ℕ} (G : LinearGaussianDAG M K d) (hdiag :
    ∀ r₁ r₂ h₁ h₂, r₁ ≠ r₂ → G.rootCov r₁ r₂ h₁ h₂ = 0) (hpd : ∀ r hr, (G.rootCov r r hr
    hr).PosDef) (hnoise : ∀ j hj, (G.noiseCov j hj).PosDef) : G.globalCov.PosDef :=
  G.globalCov_posDef (G.globalNoiseCov_posDef_of_blocks (Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ => by
      rw [Matrix.conjTranspose_apply, G.stackedRootCov_apply, G.stackedRootCov_apply]
      exact congrFun (congrFun (G.rootCov_herm r₂.1 r₁.1 r₂.2 r₁.2) i₁) i₂) fun x hx => by
      obtain ⟨⟨r₀, i₀⟩, hxi⟩ := Function.ne_iff.mp hx
      have hq : star x ⬝ᵥ G.stackedRootCov *ᵥ x = ∑ r : {r : Fin M // r.val < K}, star (fun i =>
          x ⟨r, i⟩) ⬝ᵥ G.rootCov r.1 r.1 r.2 r.2 *ᵥ (fun i => x ⟨r, i⟩) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, G.stackedRootCov_apply]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => congrArg
          (star (x ⟨r, i⟩) * ·) (Finset.sum_eq_single r (fun r' _ hne => by
            simp only [hdiag _ _ _ _ fun h => hne (Subtype.ext h.symm), Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero]) (by simp))
      rw [hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      exact add_pos_of_pos_of_nonneg ((hpd r₀.1 r₀.2).dotProduct_mulVec_pos fun h => hxi
        (congrFun h i₀)) (Finset.sum_nonneg fun r _ =>
        (hpd r.1 r.2).posSemidef.dotProduct_mulVec_nonneg _)) hnoise)
private lemma cmiSingle {M K : ℕ} {d : Fin M → ℕ} (G : LinearGaussianDAG M K d) {x y : Fin M}
    (hxK : x.val < K) (hy : K ≤ y.val) (hxy : x ≠ y) (hp : G.parents y = {x}) {S : Matrix (Fin
    (d x)) (Fin (d x)) ℂ} (hS : S.PosDef) {E : Matrix (Fin (d y)) (Fin (d x)) ℂ} {R : Matrix
    (Fin (d y)) (Fin (d y)) ℂ} (hg : G.globalCov.PosDef) (hr : G.rootCov x x hxK hxK = S) (he :
    G.edgeMat y x = E) (hn : G.noiseCov y hy = R) : G.condMutualInfo (fun _ : Unit => x) (fun _
    : Unit => y) Empty.elim = logDetHPD (R + E * S * Eᴴ) - logDetHPD R := by
  have hkxx : G.kBlock x x = S := (G.kBlock_root hxK hxK).trans hr
  have hkyx : G.kBlock y x = E * S := by rw [G.kBlock_lt hy (Fin.lt_def.mpr
    (lt_of_lt_of_le hxK hy)), hp, Finset.sum_singleton, he, hkxx]
  have hkyy : G.kBlock y y = R + E * S * Eᴴ := by rw [G.kBlock_self hy, hp,
    Finset.sum_singleton, Finset.sum_singleton, he, hkxx, hn, add_comm]
  rw [G.condMutualInfo_comm (G.supportCov_posDef hg (inj2 x y hxy)), G.condMutualInfo_empty,
    beUnit G (Kyx := R + E * S * Eᴴ) (hy := rfl) (hx := rfl) (by rw [hkyy]; rfl),
    logDetHPD_condCov_unit G (Kyy := R + E * S * Eᴴ) (Kyx := E * S) (Kxx := S) (hy := rfl)
    (hx := rfl) (by rw [hkyy]; rfl) (by rw [hkyx]; rfl) (by rw [hkxx]; rfl),
    Matrix.conjTranspose_mul, hS.isHermitian.eq, mulInvMid _ hS, add_sub_cancel_right]
  simp [logDetHPD_def]

/-- Concrete SISO linear Gaussian DAG (`M = 2`, `K = 1`, `d ≡ 1`). -/
def sisoGaussianDAG (h : ℂ) (p σ2 : ℝ) : LinearGaussianDAG 2 1 (fun _ => 1) :=
  { hK := Nat.one_lt_two, parents := fun j => if j = 0 then ∅ else {0},
    parents_root := fun {r} hr => by obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp hr); rfl,
    parents_lt := fun {j} hj i hi => by obtain rfl : j = 1 := Fin.ext (by omega); simp_all,
    rootCov _ _ _ _ := (p : ℂ) • 1, rootCov_herm _ _ _ _ := by simp [Matrix.conjTranspose_smul],
    edgeMat j i := if j = 1 ∧ i = 0 then h • 1 else 0, noiseCov _ _ := (σ2 : ℂ) • 1,
    edgeMat_eq_zero_of_not_mem := fun {j i} hij => by fin_cases j <;> fin_cases i <;> simp_all,
    noiseCov_herm := fun _ _ => by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul] }
/-- Positive definiteness of `sisoGaussianDAG.globalCov` whenever `p > 0` and `σ2 > 0`. -/
theorem sisoGaussianDAG_globalCov_posDef (h : ℂ) {p σ2 : ℝ} (hp : 0 < p) (hσ2 : 0 < σ2) :
    (sisoGaussianDAG h p σ2).globalCov.PosDef := globalCovPD_diag _ (fun _ _ h₁ h₂ hne =>
  absurd (Fin.ext (by omega)) hne) (fun _ _ => Matrix.PosDef.one.smul (by exact_mod_cast hp))
  fun _ _ => Matrix.PosDef.one.smul (by exact_mod_cast hσ2)
/-- Closed-form SISO mutual information `I(V_X; V_Y) = log (1 + |h|^2 p / σ2)`. -/
theorem sisoGaussianDAG_condMutualInfo (h : ℂ) {p σ2 : ℝ} (hp : 0 < p) (hσ2 : 0 < σ2) :
    (sisoGaussianDAG h p σ2).condMutualInfo (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit =>
      (1 : Fin 2)) Empty.elim = Real.log (1 + Complex.normSq h * p / σ2) := by
  rw [cmiSingle (sisoGaussianDAG h p σ2) (x := 0) (y := 1) Nat.zero_lt_one (le_refl 1)
    (by decide) rfl ((Matrix.PosDef.one (n := Fin 1)).smul (by exact_mod_cast hp)) (E := h • 1)
    (R := (σ2 : ℂ) • 1) (sisoGaussianDAG_globalCov_posDef h hp hσ2) rfl rfl rfl,
    show (σ2 : ℂ) • 1 + h • 1 * ((p : ℂ) • 1) * (h • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
      ((Complex.normSq h * p + σ2 : ℝ) : ℂ) • 1 from by
      ext; apply Complex.ext <;> simp [Complex.normSq] <;> ring]
  simp only [logDetHPD_def, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
    Complex.ofReal_re]
  rw [← Real.log_div (add_pos_of_nonneg_of_pos (mul_nonneg (Complex.normSq_nonneg h) hp.le)
    hσ2).ne' hσ2.ne', add_div, div_self hσ2.ne', add_comm, mul_div_assoc]
/-- Non-vacuous SISO witness (`h = 1, p = 1, σ2 = 1`) with `I(V_X; V_Y) = log 2 > 0`. -/
theorem sisoGaussianDAG_nonvacuous : (sisoGaussianDAG 1 1 1).globalCov.PosDef ∧ (sisoGaussianDAG
    1 1 1).condMutualInfo (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (1 : Fin 2))
    Empty.elim = Real.log 2 ∧ 0 < (sisoGaussianDAG 1 1 1).condMutualInfo (fun _ : Unit =>
    (0 : Fin 2)) (fun _ : Unit => (1 : Fin 2)) Empty.elim := by
  have hc := sisoGaussianDAG_condMutualInfo (1 : ℂ) one_pos one_pos; norm_num at hc
  exact ⟨sisoGaussianDAG_globalCov_posDef 1 one_pos one_pos, hc, hc.symm ▸ Real.log_pos one_lt_two⟩

/-- Node dimensions `[d₁, d₂, dY]` of the 3-node MIMO MAC DAG. -/
abbrev macNodeDim (d₁ d₂ dY : ℕ) : Fin 3 → ℕ := ![d₁, d₂, dY]
/-- Row dimensions `[r₁, r₂]` of the MAC precoder parameter matrices. -/
abbrev macRowDim (r₁ r₂ : ℕ) : Fin 2 → ℕ := ![r₁, r₂]
/-- Column dimensions `[d₁, d₂]` of the MAC precoder parameter matrices. -/
abbrev macColDim (d₁ d₂ : ℕ) : Fin 2 → ℕ := ![d₁, d₂]
/-- Joint Frobenius-product design parameter space for the two MAC precoders `(F₁, F₂)`. -/
abbrev macParam (d₁ d₂ r₁ r₂ : ℕ) := DesignParamSpace (macRowDim r₁ r₂) (macColDim d₁ d₂)
/-- Selector map picking source node `X₁` (index `0`) in the MAC DAG. -/
abbrev macX1 : Unit → Fin 3 := fun _ => 0
/-- Selector map picking source node `X₂` (index `1`) in the MAC DAG. -/
abbrev macX2 : Unit → Fin 3 := fun _ => 1
/-- Selector map picking destination node `Y` (index `2`) in the MAC DAG. -/
abbrev macY : Unit → Fin 3 := fun _ => 2
private lemma md0 {d₁ d₂ dY : ℕ} : macNodeDim d₁ d₂ dY 0 = d₁ := rfl
private lemma md1 {d₁ d₂ dY : ℕ} : macNodeDim d₁ d₂ dY 1 = d₂ := rfl
private lemma md2 {d₁ d₂ dY : ℕ} : macNodeDim d₁ d₂ dY 2 = dY := rfl
/-- Parent set function for the 3-node MAC DAG (`{0, 1}` for receiver `Y = 2`, `∅` for roots). -/
@[expose] def macParents (j : Fin 3) : Finset (Fin 3) := if j = 2 then {0, 1} else ∅
/-- Pack precoder matrices `(F₁, F₂)` into `DesignParams` for the MAC DAG. -/
@[expose] def macDesignParams {d₁ d₂ r₁ r₂ : ℕ} (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix
    (Fin r₂) (Fin d₂) ℂ) : DesignParams (macRowDim r₁ r₂) (macColDim d₁ d₂)
  | ⟨0, _⟩ => F₁ | ⟨1, _⟩ => F₂
/-- Symbolic edge-factor chains `H₁ F₁` and `H₂ F₂` for the 3-node MIMO MAC DAG. -/
@[expose] def macEdgeSpecs {d₁ d₂ dY r₁ r₂ : ℕ} (H₁ : Matrix (Fin dY) (Fin r₁) ℂ) (H₂ : Matrix
    (Fin dY) (Fin r₂) ℂ) (j i : Fin 3) : FactorChainSpec (macRowDim r₁ r₂) (macColDim d₁ d₂)
    (macNodeDim d₁ d₂ dY j) (macNodeDim d₁ d₂ dY i) := match j, i with
  | ⟨2, _⟩, ⟨0, _⟩ => .cons (.const H₁) (.single (.param 0))
  | ⟨2, _⟩, ⟨1, _⟩ => .cons (.const H₂) (.single (.param 1)) | _, _ => .single (.const 0)
private lemma macEdgeSpecs_zero {d₁ d₂ dY r₁ r₂ : ℕ} (H₁ : Matrix (Fin dY) (Fin r₁) ℂ) (H₂ :
    Matrix (Fin dY) (Fin r₂) ℂ) {j i : Fin 3} (Θ : DesignParams (macRowDim r₁ r₂) (macColDim d₁
    d₂)) (hij : i ∉ macParents j) : (macEdgeSpecs H₁ H₂ j i).eval Θ = 0 := by
  fin_cases j <;> fin_cases i <;> first | exact absurd (by decide : _ ∈ macParents _) hij |
    exact (FactorChainSpec.eval_single _ Θ).trans (FactorSpec.eval_const _ Θ)
private def macRootCov {d₁ d₂ dY : ℕ} (S₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (S₂ : Matrix (Fin d₂)
    (Fin d₂) ℂ) : ∀ r r' : Fin 3, Matrix (Fin (macNodeDim d₁ d₂ dY r)) (Fin (macNodeDim d₁ d₂
    dY r')) ℂ | ⟨0, _⟩, ⟨0, _⟩ => S₁ | ⟨1, _⟩, ⟨1, _⟩ => S₂ | _, _ => 0
private def macNoiseCov {d₁ d₂ dY : ℕ} (R : Matrix (Fin dY) (Fin dY) ℂ) : ∀ j : Fin 3, Matrix
    (Fin (macNodeDim d₁ d₂ dY j)) (Fin (macNodeDim d₁ d₂ dY j)) ℂ | ⟨2, _⟩ => R | _ => 0
private lemma inj_mac12y : Function.Injective (Sum.elim (Sum.elim macX1 macX2) (Sum.elim macY
    Empty.elim)) := fun u v h => by
  rcases u with (⟨⟩ | ⟨⟩) | (⟨⟩ | e) <;> rcases v with (⟨⟩ | ⟨⟩) | (⟨⟩ | e') <;>
    first | exact e.elim | exact e'.elim | rfl | exact absurd h (by simp [macX1, macX2, macY])
section MACModel
variable {d₁ d₂ dY r₁ r₂ : ℕ} (S₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (hS₁ : S₁.IsHermitian)
  (S₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hS₂ : S₂.IsHermitian) (R : Matrix (Fin dY) (Fin dY) ℂ)
  (hR : R.IsHermitian) (H₁ : Matrix (Fin dY) (Fin r₁) ℂ) (H₂ : Matrix (Fin dY) (Fin r₂) ℂ)
/-- Two-user MIMO MAC DAG (`M = 3`, `K = 2`) with roots `S₁, S₂`, noise `R`, edges `Hᵢ * Fᵢ`. -/
def macGaussianDAG (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix (Fin r₂) (Fin d₂) ℂ) :
    LinearGaussianDAG 3 2 (macNodeDim d₁ d₂ dY) :=
  { hK := by decide, parents := macParents, noiseCov j _ := macNoiseCov R j,
    parents_root {r} hr := (by fin_cases r <;> simp_all [macParents]),
    parents_lt {j} hj i hi := (by fin_cases j <;> fin_cases i <;> simp_all [macParents]),
    rootCov r r' _ _ := macRootCov S₁ S₂ r r', rootCov_herm r r' _ _ := by fin_cases r <;>
      fin_cases r' <;> first | exact hS₁.eq | exact hS₂.eq | exact Matrix.conjTranspose_zero,
    edgeMat j i := (macEdgeSpecs H₁ H₂ j i).eval (macDesignParams F₁ F₂),
    edgeMat_eq_zero_of_not_mem {_ _} hij := macEdgeSpecs_zero H₁ H₂ _ hij,
    noiseCov_herm j hj := by fin_cases j <;> first | (dsimp at hj; omega) | exact hR }
/-- Root-independence identity `Σ_{X₁,X₂} = 0` on `macGaussianDAG`. -/
theorem macGaussianDAG_blockExtract_x1x2_eq_zero (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix
    (Fin r₂) (Fin d₂) ℂ) : (macGaussianDAG S₁ hS₁ S₂ hS₂ R hR H₁ H₂ F₁ F₂).blockExtract macX1
      macX2 = 0 := by
  ext ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩; rw [LinearGaussianDAG.blockExtract_apply]; dsimp only [macX1, macX2]
  rw [LinearGaussianDAG.kBlock_root _ (by decide) (by decide)]; rfl
/-- `FactorChainSpec`-backed `ParametricEdgeFactorization` for the two-user MIMO MAC. -/
noncomputable def macFactorization : ParametricEdgeFactorization (macGaussianDAG S₁ hS₁ S₂ hS₂
    R hR H₁ H₂ 0 0) (macRowDim r₁ r₂) (macColDim d₁ d₂) :=
  FactorChainSpec.toParametricEdgeFactorization _ (macEdgeSpecs H₁ H₂)
    (fun Θ hij => macEdgeSpecs_zero H₁ H₂ Θ hij) (macDesignParams 0 0) (fun _ _ => rfl)
/-- Evaluates the two-user MIMO MAC DAG at `Θ : DesignParamSpace`. -/
noncomputable def macDAGAt (Θ : macParam d₁ d₂ r₁ r₂) : LinearGaussianDAG 3 2 (macNodeDim d₁ d₂
    dY) := (macFactorization S₁ hS₁ S₂ hS₂ R hR H₁ H₂).dagAt (designParamEquiv _ _ Θ)
theorem macDAGAt_eq_macGaussianDAG (Θ : macParam d₁ d₂ r₁ r₂) : macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁
    H₂ Θ = macGaussianDAG S₁ hS₁ S₂ hS₂ R hR H₁ H₂ (designParamEquiv (macRowDim r₁ r₂)
      (macColDim d₁ d₂) Θ 0) (designParamEquiv (macRowDim r₁ r₂) (macColDim d₁ d₂) Θ 1) :=
  dagExt (dagAt_parents _ _) (fun _ _ _ _ => dagAt_rootCov _ _ _ _ _ _) (by
    funext j i; rw [macDAGAt, dagAt_edgeMat]; dsimp [macFactorization]
    erw [FactorChainSpec.toParametricEdgeFactorization_factors, FactorChainSpec.toChain_eval]
    congr 1; funext k; fin_cases k <;> rfl) (fun _ _ => dagAt_noiseCov _ _ _ _)
/-- MAC sum throughput objective `I₁₂ = I(V_{X₁}, V_{X₂}; V_Y)`. -/
noncomputable def macSumThroughput (Θ : macParam d₁ d₂ r₁ r₂) : ℝ :=
  (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim
@[simp] theorem macSumThroughput_apply (Θ : macParam d₁ d₂ r₁ r₂) : macSumThroughput S₁ hS₁ S₂
    hS₂ R hR H₁ H₂ Θ = (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo
      (Sum.elim macX1 macX2) macY Empty.elim := by rfl
/-- MAC weighted sum-rate objective `α₁ I₁ + α₂ I₂`. -/
noncomputable def macWeightedSumRate (α₁ α₂ : ℝ) : macParam d₁ d₂ r₁ r₂ → ℝ :=
  linearCmiObjective (N := 2) (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂) (fun n => if n = 0 then macX1
    else macX2) (fun _ => macY) (fun n => if n = 0 then macX2 else macX1) ![α₁, α₂]
@[simp] theorem macWeightedSumRate_apply (α₁ α₂ : ℝ) (Θ : macParam d₁ d₂ r₁ r₂) :
    macWeightedSumRate S₁ hS₁ S₂ hS₂ R hR H₁ H₂ α₁ α₂ Θ = α₁ * (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂
      Θ).condMutualInfo macX1 macY macX2 + α₂ * (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂
      Θ).condMutualInfo macX2 macY macX1 := by simp [macWeightedSumRate, Fin.sum_univ_two]
/-- MAC rate-region facet sum objective `U(Θ) = I₁ + I₂ + I₁₂` (`sec04_experiments.tex:66-70`). -/
noncomputable def macFacetSum (Θ : macParam d₁ d₂ r₁ r₂) : ℝ :=
  (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo macX1 macY macX2 +
    (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo macX2 macY macX1 +
    (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo
      (Sum.elim macX1 macX2) macY Empty.elim
/-- Unfolding of `macFacetSum` into the three MAC rate-region facets `I₁ + I₂ + I₁₂`. -/
@[simp] theorem macFacetSum_apply (Θ : macParam d₁ d₂ r₁ r₂) :
    macFacetSum S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ =
      (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo macX1 macY macX2 +
        (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo macX2 macY macX1 +
        (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo
          (Sum.elim macX1 macX2) macY Empty.elim := by rfl
/-- Equivalence `macFacetSum = macWeightedSumRate 1 1 + macSumThroughput`. -/
theorem macFacetSum_eq_weightedSumRate_add_sumThroughput (Θ : macParam d₁ d₂ r₁ r₂) :
    macFacetSum S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ =
      macWeightedSumRate S₁ hS₁ S₂ hS₂ R hR H₁ H₂ 1 1 Θ +
        macSumThroughput S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ := by
  simp [macFacetSum_apply, macWeightedSumRate_apply, macSumThroughput_apply]
/-- Regularized proportional fairness objective `log(I₁ + δ) + log(I₂ + δ)` on the MAC. -/
noncomputable def macPropFairness (δ : ℝ) : macParam d₁ d₂ r₁ r₂ → ℝ :=
  propFairnessObjective (N := 2) (macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂) (fun n => if n = 0 then
    macX1 else macX2) (fun _ => macY) (fun n => if n = 0 then macX2 else macX1) δ
@[simp] theorem macPropFairness_apply (δ : ℝ) (Θ : macParam d₁ d₂ r₁ r₂) : macPropFairness S₁
    hS₁ S₂ hS₂ R hR H₁ H₂ δ Θ = Real.log ((macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo
      macX1 macY macX2 + δ) + Real.log ((macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo
      macX2 macY macX1 + δ) := by simp [macPropFairness, Fin.sum_univ_two]
private def macFacetFamily : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
/-- Composite sigmoid outage surrogate on the two-user MAC pentagon. -/
noncomputable def macOutageSurrogate (R₁ R₂ τ : ℝ) : macParam d₁ d₂ r₁ r₂ → ℝ :=
  compositeOutageSurrogate macFacetFamily (fun S Θ =>
    let G := macDAGAt S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ
    if S = {0} then G.condMutualInfo macX1 macY macX2 else if S = {1} then G.condMutualInfo
      macX2 macY macX1 else G.condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim) ![R₁, R₂] τ
@[simp] theorem macOutageSurrogate_apply (R₁ R₂ τ : ℝ) (Θ : macParam d₁ d₂ r₁ r₂) :
    macOutageSurrogate S₁ hS₁ S₂ hS₂ R hR H₁ H₂ R₁ R₂ τ Θ = 1 - tempSigmoid τ ((macDAGAt S₁ hS₁
      S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo macX1 macY macX2 - R₁) * tempSigmoid τ ((macDAGAt S₁
      hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo macX2 macY macX1 - R₂) * tempSigmoid τ ((macDAGAt
      S₁ hS₁ S₂ hS₂ R hR H₁ H₂ Θ).condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim -
      (R₁ + R₂)) := by
  rw [macOutageSurrogate, compositeOutageSurrogate_apply, macFacetFamily, Finset.prod_insert
    (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp +decide [Finset.sum_pair Fin.zero_ne_one]; ring
end MACModel
section MACTheorems
variable {d₁ d₂ dY r₁ r₂ : ℕ} {S₁ : Matrix (Fin d₁) (Fin d₁) ℂ} (hS₁ : S₁.PosDef)
  {S₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hS₂ : S₂.PosDef) {R : Matrix (Fin dY) (Fin dY) ℂ}
  (hR : R.PosDef) (H₁ : Matrix (Fin dY) (Fin r₁) ℂ) (H₂ : Matrix (Fin dY) (Fin r₂) ℂ)
local notation "m" => macGaussianDAG S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂
/-- Positive definiteness of `macGaussianDAG.globalCov` whenever `S₁, S₂, R` are `PosDef`. -/
theorem macGaussianDAG_globalCov_posDef (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix (Fin r₂)
    (Fin d₂) ℂ) : (macGaussianDAG S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂
      F₁ F₂).globalCov.PosDef := globalCovPD_diag _ (fun r₁ r₂ _ _ hne => by
    fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hne | rfl) (fun r hr => by
    fin_cases r <;> first | exact hS₁ | exact hS₂ | (dsimp at hr; omega)) fun j _ =>
    (show j = 2 from Fin.ext (by omega)) ▸ hR
/-- Two-user MAC polymatroid inequalities `I₁ ≤ I₁₂`, `I₂ ≤ I₁₂`, `I₁₂ ≤ I₁ + I₂`. -/
theorem macGaussianDAG_polymatroid_ineqs (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix (Fin r₂)
    (Fin d₂) ℂ) :
    let G := macGaussianDAG S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ F₁ F₂
    G.condMutualInfo macX1 macY macX2 ≤ G.condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim
      ∧ G.condMutualInfo macX2 macY macX1 ≤ G.condMutualInfo (Sum.elim macX1 macX2) macY
      Empty.elim ∧ G.condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim ≤ G.condMutualInfo
      macX1 macY macX2 + G.condMutualInfo macX2 macY macX1 :=
  let G := m F₁ F₂; mac_polymatroid_ineqs G macX1 macX2 macY (G.supportCov_posDef
    (macGaussianDAG_globalCov_posDef hS₁ hS₂ hR H₁ H₂ F₁ F₂) (inj3 2 0 1 (by decide)))
    (macGaussianDAG_blockExtract_x1x2_eq_zero _ _ _ _ _ _ _ _ F₁ F₂)
private lemma mac_kBlocks (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix (Fin r₂) (Fin d₂) ℂ) :
    let G := m F₁ F₂; let P₁ := H₁ * F₁; let P₂ := H₂ * F₂
    G.kBlock 2 0 = (P₁ * S₁).submatrix (Fin.cast md2) (Fin.cast md0) ∧ G.kBlock 2 1 =
      (P₂ * S₂).submatrix (Fin.cast md2) (Fin.cast md1) ∧ G.kBlock 2 2 = (R + P₁ * S₁ * P₁ᴴ +
      P₂ * S₂ * P₂ᴴ).submatrix (Fin.cast md2) (Fin.cast md2) := by
  intro G P₁ P₂
  have ⟨h00, h11, h01, h10⟩ : G.kBlock 0 0 = S₁.submatrix (Fin.cast md0) (Fin.cast md0) ∧
      G.kBlock 1 1 = S₂.submatrix (Fin.cast md1) (Fin.cast md1) ∧ G.kBlock 0 1 = 0 ∧
      G.kBlock 1 0 = 0 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> apply G.kBlock_root <;> decide
  have ⟨e0, e1⟩ : G.edgeMat 2 0 = P₁.submatrix (Fin.cast md2) (Fin.cast md0) ∧ G.edgeMat 2 1 =
      P₂.submatrix (Fin.cast md2) (Fin.cast md1) := by
    constructor <;> (dsimp [G, macGaussianDAG]; erw [FactorChainSpec.eval_cons,
      FactorSpec.eval_const, FactorChainSpec.eval_single, FactorSpec.eval_param]; rfl)
  refine ⟨by rw [G.kBlock_lt (le_refl 2) (by decide), show G.parents 2 = {0, 1} from rfl,
    Finset.sum_pair (by decide), e0, h00, h10, submCastMul, Matrix.mul_zero, add_zero],
    by rw [G.kBlock_lt (le_refl 2) (by decide), show G.parents 2 = {0, 1} from rfl,
    Finset.sum_pair (by decide), e1, h01, h11, submCastMul, Matrix.mul_zero, zero_add], ?_⟩
  rw [G.kBlock_self (le_refl 2), show G.parents 2 = {0, 1} from rfl]; simp only [Finset.sum_pair
    Fin.zero_ne_one, e0, e1, h00, h01, h10, h11, show G.noiseCov 2 (le_refl 2) = R.submatrix
    (Fin.cast md2) (Fin.cast md2) from rfl, Matrix.conjTranspose_submatrix, submCastMul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply]; ring
private lemma mac_condCov_x1x2 (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix (Fin r₂) (Fin d₂)
    ℂ) : logDetHPD ((m F₁ F₂).condCov macY (Sum.elim macX1 macX2)) = logDetHPD R := by
  set G := m F₁ F₂; let P₁ := H₁ * F₁; let P₂ := H₂ * F₂
  obtain ⟨hk20, hk21, hk22⟩ := mac_kBlocks hS₁ hS₂ hR H₁ H₂ F₁ F₂
  let e12 : (Σ u, Fin (macNodeDim d₁ d₂ dY (Sum.elim macX1 macX2 u))) ≃ Fin d₁ ⊕ Fin d₂ :=
    ⟨fun | ⟨.inl _, a⟩ => .inl a | ⟨.inr _, b⟩ => .inr b, Sum.elim (⟨.inl (), ·⟩) (⟨.inr (), ·⟩),
      fun | ⟨.inl ⟨⟩, _⟩ => rfl | ⟨.inr ⟨⟩, _⟩ => rfl, Sum.rec (fun _ => rfl) (fun _ => rfl)⟩
  have hXX : G.blockExtract (Sum.elim macX1 macX2) (Sum.elim macX1 macX2) = (Matrix.fromBlocks
      S₁ 0 0 S₂).submatrix e12 e12 := Matrix.ext fun ⟨u, _⟩ ⟨v, _⟩ => by
    rcases u with ⟨⟩ | ⟨⟩ <;> rcases v with ⟨⟩ | ⟨⟩ <;> (
      rw [G.blockExtract_apply]; dsimp only [macX1, macX2, Sum.elim]
      rw [G.kBlock_root (by decide) (by decide)]; rfl)
  have hYX : G.blockExtract macY (Sum.elim macX1 macX2) = (Matrix.fromCols (P₁ * S₁)
      (P₂ * S₂)).submatrix (uCast md2) e12 := Matrix.ext fun ⟨⟨⟩, i⟩ => fun
    | ⟨.inl ⟨⟩, j⟩ => (G.blockExtract_apply _ _ _ _).trans (congrFun (congrFun hk20 i) j)
    | ⟨.inr ⟨⟩, j⟩ => (G.blockExtract_apply _ _ _ _).trans (congrFun (congrFun hk21 i) j)
  rw [G.condCov_def, beCT G (Sum.elim macX1 macX2) macY, beUnit G hk22, hYX, hXX,
    Matrix.inv_submatrix_equiv, fromBlocksInv hS₁ hS₂, Matrix.conjTranspose_submatrix,
    (by ext (i|i) j <;> rfl : ((P₁ * S₁).fromCols (P₂ * S₂))ᴴ = (P₁ * S₁)ᴴ.fromRows (P₂ * S₂)ᴴ),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add]; rw [Matrix.fromCols_mul_fromRows,
    Matrix.conjTranspose_mul P₁ S₁, Matrix.conjTranspose_mul P₂ S₂, hS₁.isHermitian.eq,
    hS₂.isHermitian.eq, mulInvMid _ hS₁, mulInvMid _ hS₂, submSub, add_assoc R,
    add_sub_cancel_right]; erw [logDetHPD_def, Matrix.det_submatrix_equiv_self, ← logDetHPD_def]
/-- Closed-form log-det expressions for `I₁`, `I₂`, and `I₁₂` on `macGaussianDAG` (`ex:mac`). -/
theorem macGaussianDAG_condMutualInfo_formulas (F₁ : Matrix (Fin r₁) (Fin d₁) ℂ) (F₂ : Matrix
    (Fin r₂) (Fin d₂) ℂ) :
    let G := macGaussianDAG S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ F₁ F₂
    G.condMutualInfo macX1 macY macX2 = logDetHPD (R + (H₁ * F₁) * S₁ * (H₁ * F₁)ᴴ) - logDetHPD
      R ∧ G.condMutualInfo macX2 macY macX1 = logDetHPD (R + (H₂ * F₂) * S₂ * (H₂ * F₂)ᴴ) -
      logDetHPD R ∧ G.condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim = logDetHPD (R + (H₁
      * F₁) * S₁ * (H₁ * F₁)ᴴ + (H₂ * F₂) * S₂ * (H₂ * F₂)ᴴ) - logDetHPD R := by
  intro G; have hglob := macGaussianDAG_globalCov_posDef hS₁ hS₂ hR H₁ H₂ F₁ F₂
  obtain ⟨hk20, hk21, hk22⟩ := mac_kBlocks hS₁ hS₂ hR H₁ H₂ F₁ F₂
  have hc12 := mac_condCov_x1x2 hS₁ hS₂ hR H₁ H₂ F₁ F₂
  have hdet21 := (G.logDetHPD_condCov_reindex macY (Sum.elim macX2 macX1) (.refl _)
    (.sumComm _ _)).symm.trans (congrArg (fun f => logDetHPD (G.condCov macY f))
      (funext (Sum.rec (fun _ => rfl) (fun _ => rfl))) |>.trans hc12)
  refine ⟨by rw [G.condMutualInfo_comm (G.supportCov_posDef hglob (inj3 0 2 1 (by decide))),
    G.condMutualInfo_def, logDetHPD_condCov_unit G hk22 hk21 (G.kBlock_root (by decide)
    (by decide)), hc12, Matrix.conjTranspose_mul (H₂ * F₂) S₂, hS₂.isHermitian.eq, mulInvMid _
    hS₂, add_sub_cancel_right], by rw [G.condMutualInfo_comm (G.supportCov_posDef hglob (inj3 1
    2 0 (by decide))), G.condMutualInfo_def, logDetHPD_condCov_unit G hk22 hk20 (G.kBlock_root
    (by decide) (by decide)), hdet21, Matrix.conjTranspose_mul (H₁ * F₁) S₁, hS₁.isHermitian.eq,
    mulInvMid _ hS₁, add_right_comm R, add_sub_cancel_right], ?_⟩
  rw [G.condMutualInfo_comm (G.supportCov_posDef hglob inj_mac12y), G.condMutualInfo_empty,
    beUnit G hk22, hc12]; erw [logDetHPD_def, Matrix.det_submatrix_equiv_self, ← logDetHPD_def]
/-- End-to-end differentiability of all four MAC scalar objectives on `DesignParamSpace`. -/
theorem differentiableAt_macObjectives (Θ₀ : macParam d₁ d₂ r₁ r₂) : DifferentiableAt ℝ
    (macSumThroughput S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂) Θ₀ ∧
    (∀ α₁ α₂ : ℝ, DifferentiableAt ℝ (macWeightedSumRate S₁ hS₁.isHermitian S₂ hS₂.isHermitian R
      hR.isHermitian H₁ H₂ α₁ α₂) Θ₀) ∧ (∀ δ : ℝ, 0 < (macDAGAt S₁ hS₁.isHermitian S₂
      hS₂.isHermitian R hR.isHermitian H₁ H₂ Θ₀).condMutualInfo macX1 macY macX2 + δ → 0 <
      (macDAGAt S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ Θ₀).condMutualInfo
      macX2 macY macX1 + δ → DifferentiableAt ℝ (macPropFairness S₁ hS₁.isHermitian S₂
      hS₂.isHermitian R hR.isHermitian H₁ H₂ δ) Θ₀) ∧ (∀ R₁ R₂ τ : ℝ, DifferentiableAt ℝ
      (macOutageSurrogate S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ R₁ R₂ τ)
      Θ₀) := by
  let dag := macDAGAt S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂
  have hd {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ] (eA : α → Fin 3)
      (eC : γ → Fin 3) (hinj : Function.Injective (Sum.elim eA (Sum.elim macY eC))) :
      DifferentiableAt ℝ (fun Θ => (dag Θ).condMutualInfo eA macY eC) Θ₀ :=
    differentiableAt_factorChainSpec_condMutualInfo (macEdgeSpecs H₁ H₂)
      (fun Θ hij => macEdgeSpecs_zero H₁ H₂ Θ hij) (macDesignParams 0 0) (fun _ _ => rfl)
      (by change ((dag Θ₀).blockExtract _ _).PosDef; dsimp [dag]; rw [macDAGAt_eq_macGaussianDAG]
          exact (m _ _).supportCov_posDef
            (macGaussianDAG_globalCov_posDef hS₁ hS₂ hR H₁ H₂ _ _) hinj)
  have h1 := hd macX1 macX2 (inj3 0 2 1 (by decide)); have h2 := hd macX2 macX1
    (inj3 1 2 0 (by decide)); have h12 := hd (Sum.elim macX1 macX2) Empty.elim inj_mac12y
  refine ⟨h12, fun α₁ α₂ => ((h1.const_mul α₁).add (h2.const_mul α₂)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (macWeightedSumRate_apply _ _ _ _ _ _ _ _ α₁ α₂)), fun δ _ _ =>
    differentiableAt_propFairnessObjective (fun n => by fin_cases n <;> assumption)
      (fun n => by fin_cases n <;> assumption), fun R₁ R₂ τ =>
    differentiableAt_compositeOutageSurrogate macFacetFamily _ ![R₁, R₂] τ fun S hS => by
      rcases by simpa [macFacetFamily] using hS with rfl | rfl | rfl <;> split_ifs <;>
        first | exact absurd rfl ‹_› | exact absurd ‹_› (by decide) | assumption⟩
/-- Non-negativity of the MAC rate-region facet sum `U(Θ) ≥ 0` on `DesignParamSpace`. -/
theorem macFacetSum_nonneg (Θ : macParam d₁ d₂ r₁ r₂) :
    0 ≤ macFacetSum S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ Θ := by
  rw [macFacetSum_apply, macDAGAt_eq_macGaussianDAG]
  let G := m (designParamEquiv (macRowDim r₁ r₂) (macColDim d₁ d₂) Θ 0)
    (designParamEquiv (macRowDim r₁ r₂) (macColDim d₁ d₂) Θ 1)
  have hg := macGaussianDAG_globalCov_posDef hS₁ hS₂ hR H₁ H₂
    (designParamEquiv (macRowDim r₁ r₂) (macColDim d₁ d₂) Θ 0)
    (designParamEquiv (macRowDim r₁ r₂) (macColDim d₁ d₂) Θ 1)
  exact add_nonneg (add_nonneg
    (G.condMutualInfo_nonneg (G.supportCov_posDef hg (inj3 0 2 1 (by decide))))
    (G.condMutualInfo_nonneg (G.supportCov_posDef hg (inj3 1 2 0 (by decide)))))
    (G.condMutualInfo_nonneg (G.supportCov_posDef hg inj_mac12y))
/-- Differentiability of the MAC rate-region facet sum `U = I₁ + I₂ + I₁₂`
(`sec04_experiments.tex:66-70`). -/
theorem differentiableAt_macFacetSum (Θ₀ : macParam d₁ d₂ r₁ r₂) :
    DifferentiableAt ℝ
      (macFacetSum S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂) Θ₀ := by
  obtain ⟨hs, hw, _, _⟩ := differentiableAt_macObjectives hS₁ hS₂ hR H₁ H₂ Θ₀
  rw [show macFacetSum S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ =
      macWeightedSumRate S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ 1 1 +
        macSumThroughput S₁ hS₁.isHermitian S₂ hS₂.isHermitian R hR.isHermitian H₁ H₂ from
    funext fun Θ => by
      simp only [Pi.add_apply]
      exact macFacetSum_eq_weightedSumRate_add_sumThroughput _ _ _ _ _ _ _ _ Θ]
  exact (hw 1 1).add hs
end MACTheorems
private lemma logDetHPD_two {A : Matrix (Fin 2) (Fin 2) ℂ} {a b c d : ℝ}
    (h00 : A 0 0 = a) (h01 : A 0 1 = b) (h10 : A 1 0 = c) (h11 : A 1 1 = d) :
    logDetHPD A = Real.log (a * d - b * c) := by
  rw [logDetHPD_def, Matrix.det_fin_two, h00, h01, h10, h11]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
private lemma sum_normSq_one (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((1 : Matrix (Fin n) (Fin n) ℂ) i j) = (n : ℝ) := by
  simp [Matrix.one_apply, apply_ite Complex.normSq]
/-- Uniform unprecoded initialization `(I_{d₁}, I_{d₂})` in `DesignParamSpace`. -/
noncomputable def macUniformInit (d₁ d₂ : ℕ) : macParam d₁ d₂ d₁ d₂ := WithLp.toLp 2 (fun
  | ⟨0, _⟩ => (1 : Matrix (Fin d₁) (Fin d₁) ℂ) | ⟨1, _⟩ => (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
  : ∀ k : Fin 2, Matrix (Fin (macRowDim d₁ d₂ k)) (Fin (macColDim d₁ d₂ k)) ℂ)
/-- Uniform initialization `(I_{d₁}, I_{d₂})` lies on `totalPowerBall` boundary `P = d₁ + d₂`. -/
theorem macUniformInit_norm_sq (d₁ d₂ : ℕ) : ‖macUniformInit d₁ d₂‖ ^ 2 = (d₁ : ℝ) + (d₂ : ℝ)
    ∧ macUniformInit d₁ d₂ ∈ totalPowerBall (macRowDim d₁ d₂) (macColDim d₁ d₂) (d₁ + d₂) := by
  have hsq : ∑ k : Fin 2, ∑ i, ∑ j, Complex.normSq (macUniformInit d₁ d₂ k i j) = (d₁ : ℝ) +
      (d₂ : ℝ) := by
    rw [Fin.sum_univ_two]; exact congrArg₂ (· + ·) (sum_normSq_one d₁) (sum_normSq_one d₂)
  exact ⟨by simp only [PiLp.norm_sq_eq_of_L2, Matrix.frobenius_norm_sq_eq_sum_normSq, hsq],
    mem_totalPowerBall_iff.mpr hsq.le⟩
/-- Symmetric `d₁ = d₂ = d` specialization placing `(I_d, I_d)` on `totalPowerBall`. -/
theorem macUniformInit_diag_mem_totalPowerBall (d : ℕ) : ‖macUniformInit d d‖ ^ 2 = 2 * (d : ℝ)
    ∧ macUniformInit d d ∈ totalPowerBall (macRowDim d d) (macColDim d d) (2 * d) := by
  simpa [two_mul] using macUniformInit_norm_sq d d
/-- Table 1 (`sec04_experiments.tex:58-77`) `d = 4, P = 8` uniform initialization check:
`‖(I_4, I_4)‖^2 = 8` on the `totalPowerBall` boundary. -/
theorem macUniformInit_4_4_mem_totalPowerBall :
    ‖macUniformInit 4 4‖ ^ 2 = 8 ∧
      macUniformInit 4 4 ∈ totalPowerBall (macRowDim 4 4) (macColDim 4 4) 8 := by
  have h := macUniformInit_norm_sq 4 4
  exact ⟨by have h1 := h.1; norm_num at h1; exact h1, by convert h.2; norm_num⟩
/-- Concrete non-vacuous `d = 2` non-diagonal, non-commuting MIMO MAC witness (`ex:mac`)
satisfying `H₁ * H₂ ≠ H₂ * H₁`, exact log-determinant values `(I₁, I₂, I₁₂) = (log 5, log 5,
log 12)`, strict positivity, the non-degenerate pentagon regime, `totalPowerBall` membership at
`d = 2, P = 4`, and the Table 1 `d = 4, P = 8` uniform-power boundary check. -/
theorem macGaussianDAG_nonvacuous :
    let id2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
    let G := macGaussianDAG id2 Matrix.isHermitian_one id2 Matrix.isHermitian_one id2
      Matrix.isHermitian_one H₁ H₂ id2 id2
    let I₁ := G.condMutualInfo macX1 macY macX2
    let I₂ := G.condMutualInfo macX2 macY macX1
    let I₁₂ := G.condMutualInfo (Sum.elim macX1 macX2) macY Empty.elim
    H₁ * H₂ ≠ H₂ * H₁ ∧ G.globalCov.PosDef ∧
      I₁ = Real.log 5 ∧ I₂ = Real.log 5 ∧ I₁₂ = Real.log 12 ∧
      0 < I₁ ∧ 0 < I₂ ∧ (I₁ ≤ I₁₂ ∧ I₂ ≤ I₁₂ ∧ I₁₂ ≤ I₁ + I₂) ∧
      macUniformInit 2 2 ∈ totalPowerBall (macRowDim 2 2) (macColDim 2 2) 4 ∧
      ‖macUniformInit 4 4‖ ^ 2 = 8 ∧
      macUniformInit 4 4 ∈ totalPowerBall (macRowDim 4 4) (macColDim 4 4) 8 := by
  intro id2 H₁ H₂ G I₁ I₂ I₁₂
  have pd2 : id2.PosDef := Matrix.PosDef.one
  have hnc : H₁ * H₂ ≠ H₂ * H₁ := fun h => by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [H₁, H₂, Matrix.mul_apply, Fin.sum_univ_two] at h00
  obtain ⟨h1, h2, h12⟩ := macGaussianDAG_condMutualInfo_formulas pd2 pd2 pd2 H₁ H₂ id2 id2
  have hR0 : logDetHPD id2 = 0 := by simp [id2, logDetHPD_def]
  have h1' : I₁ = Real.log 5 := by
    dsimp only [I₁, G]
    rw [h1, hR0, sub_zero, logDetHPD_two (a := 3) (b := 1) (c := 1) (d := 2)]
    · norm_num
    all_goals simp [id2, H₁, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    all_goals norm_num
  have h2' : I₂ = Real.log 5 := by
    dsimp only [I₂, G]
    rw [h2, hR0, sub_zero, logDetHPD_two (a := 2) (b := 1) (c := 1) (d := 3)]
    · norm_num
    all_goals simp [id2, H₂, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    all_goals norm_num
  have h12' : I₁₂ = Real.log 12 := by
    dsimp only [I₁₂, G]
    rw [h12, hR0, sub_zero, logDetHPD_two (a := 4) (b := 2) (c := 2) (d := 4)]
    · norm_num
    all_goals simp [id2, H₁, H₂, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    all_goals norm_num
  have h44 := macUniformInit_4_4_mem_totalPowerBall
  refine ⟨hnc, macGaussianDAG_globalCov_posDef pd2 pd2 pd2 H₁ H₂ id2 id2, h1', h2', h12',
    h1'.symm ▸ Real.log_pos (by norm_num), h2'.symm ▸ Real.log_pos (by norm_num),
    macGaussianDAG_polymatroid_ineqs pd2 pd2 pd2 H₁ H₂ id2 id2,
    by convert (macUniformInit_norm_sq 2 2).2; norm_num, h44.1, h44.2⟩

/-- Node dimensions `[dX, dY, dZ]` of the 3-node MIMO wiretap DAG (`X`, `Y`, `Z`). -/
abbrev wiretapNodeDim (dX dY dZ : ℕ) : Fin 3 → ℕ := ![dX, dY, dZ]
/-- Selector map picking transmitter node `X` (index `0`) in the wiretap DAG. -/
abbrev wtX : Unit → Fin 3 := fun _ => 0
/-- Selector map picking legitimate receiver node `Y` (index `1`) in the wiretap DAG. -/
abbrev wtY : Unit → Fin 3 := fun _ => 1
/-- Selector map picking eavesdropper node `Z` (index `2`) in the wiretap DAG. -/
abbrev wtZ : Unit → Fin 3 := fun _ => 2
/-- Parent set function for the 3-node wiretap DAG (`{0}` for `Y = 1` and `Z = 2`, `∅` for `X`). -/
@[expose] def wiretapParents (j : Fin 3) : Finset (Fin 3) := if j = 0 then ∅ else {0}
/-- Non-root noise covariance family for the wiretap DAG (`R_Y` at `1`, `R_Z` at `2`). -/
@[expose] def wtNoiseCov {dX dY dZ : ℕ} (R_Y : Matrix (Fin dY) (Fin dY) ℂ) (R_Z : Matrix
    (Fin dZ) (Fin dZ) ℂ) : ∀ j : Fin 3, Matrix (Fin (wiretapNodeDim dX dY dZ j))
    (Fin (wiretapNodeDim dX dY dZ j)) ℂ | ⟨1, _⟩ => R_Y | ⟨2, _⟩ => R_Z | _ => 0
/-- Fixed outgoing receiver channel family `(H_Y, H_Z)` for the wiretap DAG. -/
@[expose] def wtHAll {dX dY dZ r : ℕ} (H_Y : Matrix (Fin dY) (Fin r) ℂ) (H_Z : Matrix (Fin dZ)
    (Fin r) ℂ) : ∀ j : Fin 3, Matrix (Fin (wiretapNodeDim dX dY dZ j)) (Fin r) ℂ
  | ⟨1, _⟩ => H_Y | ⟨2, _⟩ => H_Z | _ => 0
private def wtRootCov {dX dY dZ : ℕ} (S_X : Matrix (Fin dX) (Fin dX) ℂ) : ∀ r₁ r₂ : Fin 3,
    Matrix (Fin (wiretapNodeDim dX dY dZ r₁)) (Fin (wiretapNodeDim dX dY dZ r₂)) ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => S_X | _, _ => 0
section WiretapModel
variable {dX dY dZ r : ℕ} (S_X : Matrix (Fin dX) (Fin dX) ℂ) (hSX : S_X.IsHermitian)
  (R_Y : Matrix (Fin dY) (Fin dY) ℂ) (hRY : R_Y.IsHermitian) (R_Z : Matrix (Fin dZ) (Fin dZ) ℂ)
  (hRZ : R_Z.IsHermitian) (H_Y : Matrix (Fin dY) (Fin r) ℂ) (H_Z : Matrix (Fin dZ) (Fin r) ℂ)
/-- Fan-out parameterization of the MIMO wiretap DAG by independent per-target matrices `Fs`. -/
def wiretapFanOutDAG (Fs : Fin 3 → Matrix (Fin r) (Fin dX) ℂ) :
    LinearGaussianDAG 3 1 (wiretapNodeDim dX dY dZ) :=
  { hK := by decide, parents := wiretapParents, rootCov r₁ r₂ _ _ := wtRootCov S_X r₁ r₂,
    parents_root {r'} hr' := (by obtain rfl : r' = 0 := Fin.ext (Nat.lt_one_iff.mp hr'); rfl),
    parents_lt {j} hj i hi := (by fin_cases j <;> fin_cases i <;> simp_all [wiretapParents]),
    rootCov_herm r₁ r₂ _ _ := by
      fin_cases r₁ <;> fin_cases r₂ <;> first | exact hSX.eq | exact Matrix.conjTranspose_zero,
    edgeMat j i := if h : i = 0 then h ▸ (relayOutgoingFactorization (wtHAll H_Y H_Z j)
      (Fs j)).eval else 0, noiseCov j _ := wtNoiseCov R_Y R_Z j,
    edgeMat_eq_zero_of_not_mem {j i} hij := dite_eq_right_iff.mpr fun h => (by
      subst h; obtain rfl : j = 0 := by fin_cases j <;> simp_all [wiretapParents]
      rw [relayOutgoingFactorization_eval]; exact Matrix.zero_mul _),
    noiseCov_herm j hj := by fin_cases j <;> first | (dsimp at hj; omega) | exact hRY | exact hRZ }
/-- MIMO wiretap linear Gaussian DAG (`M = 3`, `K = 1`) with shared outgoing precoder `F`. -/
def wiretapGaussianDAG (F : Matrix (Fin r) (Fin dX) ℂ) : LinearGaussianDAG 3 1 (wiretapNodeDim
    dX dY dZ) := wiretapFanOutDAG S_X hSX R_Y hRY R_Z hRZ H_Y H_Z (fun _ => F)
/-- Leakage-constrained MIMO wiretap Lagrangian `U_λ(F) = I(V_X; V_Y) - λ I(V_X; V_Z)`. -/
noncomputable def wiretapLagrangian (lam : ℝ) (F : Matrix (Fin r) (Fin dX) ℂ) : ℝ :=
  cmiLagrangian (Nc := 1) (fun X => (wiretapGaussianDAG S_X hSX R_Y hRY R_Z hRZ H_Y H_Z
    X).condMutualInfo wtX wtY Empty.elim) (fun _ X => (wiretapGaussianDAG S_X hSX R_Y hRY R_Z
    hRZ H_Y H_Z X).condMutualInfo wtX wtZ Empty.elim) (fun _ => lam) F
@[simp] theorem wiretapLagrangian_apply (lam : ℝ) (F : Matrix (Fin r) (Fin dX) ℂ) :
    wiretapLagrangian S_X hSX R_Y hRY R_Z hRZ H_Y H_Z lam F = (wiretapGaussianDAG S_X hSX R_Y
      hRY R_Z hRZ H_Y H_Z F).condMutualInfo wtX wtY Empty.elim - lam * (wiretapGaussianDAG S_X
      hSX R_Y hRY R_Z hRZ H_Y H_Z F).condMutualInfo wtX wtZ Empty.elim := by
  simp [wiretapLagrangian]
/-- MIMO wiretap secrecy rate `I(V_X; V_Y) - I(V_X; V_Z)`. -/
noncomputable def wiretapSecrecyRate (F : Matrix (Fin r) (Fin dX) ℂ) : ℝ :=
  wiretapLagrangian S_X hSX R_Y hRY R_Z hRZ H_Y H_Z 1 F
@[simp] theorem wiretapSecrecyRate_apply (F : Matrix (Fin r) (Fin dX) ℂ) : wiretapSecrecyRate
    S_X hSX R_Y hRY R_Z hRZ H_Y H_Z F = (wiretapGaussianDAG S_X hSX R_Y hRY R_Z hRZ H_Y H_Z
      F).condMutualInfo wtX wtY Empty.elim - (wiretapGaussianDAG S_X hSX R_Y hRY R_Z hRZ H_Y H_Z
      F).condMutualInfo wtX wtZ Empty.elim := by simp [wiretapSecrecyRate]
end WiretapModel
section WiretapTheorems
variable {dX dY dZ r : ℕ} {S_X : Matrix (Fin dX) (Fin dX) ℂ} (hSX : S_X.PosDef)
  {R_Y : Matrix (Fin dY) (Fin dY) ℂ} (hRY : R_Y.PosDef) {R_Z : Matrix (Fin dZ) (Fin dZ) ℂ}
  (hRZ : R_Z.PosDef) (H_Y : Matrix (Fin dY) (Fin r) ℂ) (H_Z : Matrix (Fin dZ) (Fin r) ℂ)
local notation "wDAG" => wiretapGaussianDAG S_X hSX.isHermitian R_Y hRY.isHermitian R_Z
  hRZ.isHermitian H_Y H_Z
/-- Positive definiteness of `wiretapGaussianDAG.globalCov`. -/
theorem wiretapGaussianDAG_globalCov_posDef (F : Matrix (Fin r) (Fin dX) ℂ) :
    (wiretapGaussianDAG S_X hSX.isHermitian R_Y hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z
      F).globalCov.PosDef := globalCovPD_diag _ (fun _ _ h₁ h₂ hne => absurd (Fin.ext
  (by omega)) hne) (fun r hr => by obtain rfl : r = 0 := Fin.ext (by omega); exact hSX) fun j
  hj => by fin_cases j <;> first | (dsimp at hj; omega) | exact hRY | exact hRZ
/-- Closed-form mutual informations `I(V_X; V_Y)` and `I(V_X; V_Z)` on `wiretapGaussianDAG`. -/
theorem wiretapGaussianDAG_condMutualInfo_formulas (F : Matrix (Fin r) (Fin dX) ℂ) :
    let G := wiretapGaussianDAG S_X hSX.isHermitian R_Y hRY.isHermitian R_Z hRZ.isHermitian H_Y
      H_Z F
    G.condMutualInfo wtX wtY Empty.elim = logDetHPD (R_Y + (H_Y * F) * S_X * (H_Y * F)ᴴ) -
      logDetHPD R_Y ∧ G.condMutualInfo wtX wtZ Empty.elim = logDetHPD (R_Z + (H_Z * F) * S_X *
      (H_Z * F)ᴴ) - logDetHPD R_Z := by
  intro G; have hglob := wiretapGaussianDAG_globalCov_posDef hSX hRY hRZ H_Y H_Z F
  exact ⟨cmiSingle G (x := 0) (y := 1) (by decide) (by decide) (by decide) rfl hSX hglob rfl
    (relayOutgoingFactorization_eval _ F) rfl, cmiSingle G (x := 0) (y := 2) (by decide)
    (by decide) (by decide) rfl hSX hglob rfl (relayOutgoingFactorization_eval _ F) rfl⟩
private lemma differentiableAt_wiretapCMI (F₀ : Matrix (Fin r) (Fin dX) ℂ) (eB : Unit → Fin 3)
    (hinj : Function.Injective (Sum.elim wtX (Sum.elim eB Empty.elim))) : DifferentiableAt ℝ
    (fun F => (wDAG F).condMutualInfo wtX eB Empty.elim) F₀ := differentiableAt_condMutualInfo
  wDAG (fun _ => rfl) (fun _ _ _ _ => differentiableAt_const _) (fun _ _ =>
    differentiableAt_const _) (fun j i => if hi : i = 0 then hi ▸
    differentiableAt_relayOutgoingFactorization_eval _ differentiableAt_id else by
      simp [wiretapGaussianDAG, wiretapFanOutDAG, hi]) ((wDAG F₀).supportCov_posDef
    (wiretapGaussianDAG_globalCov_posDef hSX hRY hRZ H_Y H_Z F₀) hinj)
/-- Differentiability and fan-out gradient of `wiretapLagrangian` and `wiretapSecrecyRate`. -/
theorem wiretapLagrangian_diff_and_fanOut_grad (lam : ℝ) (F₀ : Matrix (Fin r) (Fin dX) ℂ) :
    DifferentiableAt ℝ (wiretapLagrangian S_X hSX.isHermitian R_Y hRY.isHermitian R_Z
      hRZ.isHermitian H_Y H_Z lam) F₀ ∧ DifferentiableAt ℝ (wiretapSecrecyRate S_X
      hSX.isHermitian R_Y hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z) F₀ ∧ wirtingerConjDeriv
      (wiretapLagrangian S_X hSX.isHermitian R_Y hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z
      lam) F₀ = wirtingerConjDeriv (fun X => (wiretapGaussianDAG S_X hSX.isHermitian R_Y
      hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z X).condMutualInfo wtX wtY Empty.elim) F₀ -
      (lam : ℂ) • wirtingerConjDeriv (fun X => (wiretapGaussianDAG S_X hSX.isHermitian R_Y
      hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z X).condMutualInfo wtX wtZ Empty.elim) F₀ := by
  have hY := differentiableAt_wiretapCMI hSX hRY hRZ H_Y H_Z F₀ wtY (inj2 0 1 (by decide))
  have hZ := differentiableAt_wiretapCMI hSX hRY hRZ H_Y H_Z F₀ wtZ (inj2 0 2 (by decide))
  exact ⟨(funext (wiretapLagrangian_apply _ _ _ _ _ _ _ _ lam)).symm ▸ hY.sub (hZ.const_mul lam),
    (funext (wiretapSecrecyRate_apply _ _ _ _ _ _ _ _)).symm ▸ hY.sub hZ, by
      rw [funext (wiretapLagrangian_apply _ _ _ _ _ _ _ _ lam), wirtingerConjDeriv_sub hY
        (hZ.const_mul lam), wirtingerConjDeriv_const_smul lam hZ]⟩
/-- Fan-out Wirtinger gradient aggregation over `1 ← 0` and `2 ← 0`. -/
theorem wirtingerConjDeriv_wiretap_relayFanOut (F : Matrix (Fin r) (Fin dX) ℂ) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin 3) (eB : β → Fin 3) (eC : γ → Fin 3) (hinj : Function.Injective (Sum.elim eA
      (Sum.elim eB eC))) : wirtingerConjDeriv (fun X => (wiretapGaussianDAG S_X hSX.isHermitian
      R_Y hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z X).condMutualInfo eA eB eC) F = ∑ j :
      Fin 3, wirtingerConjDeriv (fun X => (wiretapFanOutDAG S_X hSX.isHermitian R_Y
      hRY.isHermitian R_Z hRZ.isHermitian H_Y H_Z (Function.update (fun _ => F) j
      X)).condMutualInfo eA eB eC) F :=
  let G0 := wDAG F; wirtingerConjDeriv_relayOutgoingFanOut G0.hK wiretapParents G0.parents_root
    G0.parents_lt G0.rootCov G0.rootCov_herm G0.noiseCov G0.noiseCov_herm 0 (wtHAll H_Y H_Z)
    (fun | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, h | ⟨2, _⟩, h => by simp [wiretapParents] at h)
    (fun _ _ => 0) (fun _ _ _ => rfl) eA eB eC F
    (G0.supportCov_posDef (wiretapGaussianDAG_globalCov_posDef hSX hRY hRZ H_Y H_Z F) hinj)
end WiretapTheorems
/-- Table 1 (`sec04_experiments.tex:135-148`) `d = 4, P = 8` uniform precoder check:
`‖I_4‖^2 = 4 ≤ 8` inside `frobeniusBall 8`. -/
theorem wiretapUniformInit_4_mem_frobeniusBall :
    let F4 : Matrix (Fin 4) (Fin 4) ℂ := 1
    ‖F4‖ ^ 2 = 4 ∧ F4 ∈ frobeniusBall 8 := by
  have hsq : ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ^ 2 = 4 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, sum_normSq_one]; norm_num
  exact ⟨hsq, by
    rw [mem_frobeniusBall_iff, ← Matrix.frobenius_norm_sq_eq_sum_normSq, hsq]; norm_num⟩
/-- Concrete non-vacuous `d = 2` non-diagonal, non-commuting MIMO wiretap witness
(`sec:exp_secrecy`) with `H_Y * H_Z ≠ H_Z * H_Y`, non-identity precoder `F ≠ 1` in
`frobeniusBall 8` (`‖F‖^2 = 3`), exact rates `I(V_X; V_Y) = log 18`, `I(V_X; V_Z) = log 8`,
and positive secrecy rate `log (9 / 4) > 0`. -/
theorem wiretapGaussianDAG_nonvacuous :
    let id2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H_Y : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 2]
    let H_Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
    let F : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
    let G := wiretapGaussianDAG id2 Matrix.isHermitian_one id2 Matrix.isHermitian_one id2
      Matrix.isHermitian_one H_Y H_Z F
    H_Y * H_Z ≠ H_Z * H_Y ∧ F ≠ 1 ∧ G.globalCov.PosDef ∧
      G.condMutualInfo wtX wtY Empty.elim = Real.log 18 ∧
      G.condMutualInfo wtX wtZ Empty.elim = Real.log 8 ∧
      wiretapSecrecyRate id2 Matrix.isHermitian_one id2 Matrix.isHermitian_one id2
        Matrix.isHermitian_one H_Y H_Z F = Real.log (9 / 4) ∧
      0 < wiretapSecrecyRate id2 Matrix.isHermitian_one id2 Matrix.isHermitian_one id2
        Matrix.isHermitian_one H_Y H_Z F ∧
      ‖F‖ ^ 2 = 3 ∧ F ∈ frobeniusBall 8 := by
  intro id2 H_Y H_Z F G
  have pd2 : id2.PosDef := Matrix.PosDef.one
  have hnc : H_Y * H_Z ≠ H_Z * H_Y := fun h => by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [H_Y, H_Z, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hF_ne : F ≠ 1 := fun h => by
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
    simp [F] at h10
  obtain ⟨hXY, hXZ⟩ := wiretapGaussianDAG_condMutualInfo_formulas pd2 pd2 pd2 H_Y H_Z F
  have hR0 : logDetHPD id2 = 0 := by simp [id2, logDetHPD_def]
  have hXY' : G.condMutualInfo wtX wtY Empty.elim = Real.log 18 := by
    dsimp only [G]
    rw [hXY, hR0, sub_zero, logDetHPD_two (a := 6) (b := 6) (c := 6) (d := 9)]
    · norm_num
    all_goals simp [id2, H_Y, F, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.conj_ofNat]
    all_goals norm_num
  have hXZ' : G.condMutualInfo wtX wtZ Empty.elim = Real.log 8 := by
    dsimp only [G]
    rw [hXZ, hR0, sub_zero, logDetHPD_two (a := 2) (b := 2) (c := 2) (d := 6)]
    · norm_num
    all_goals simp [id2, H_Z, F, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    all_goals norm_num
  have hsec : wiretapSecrecyRate id2 Matrix.isHermitian_one id2 Matrix.isHermitian_one id2
      Matrix.isHermitian_one H_Y H_Z F = Real.log (9 / 4) := by
    rw [wiretapSecrecyRate_apply, hXY', hXZ', ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hF_sq : ‖F‖ ^ 2 = 3 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [F, Fin.sum_univ_two]
    norm_num
  refine ⟨hnc, hF_ne, wiretapGaussianDAG_globalCov_posDef pd2 pd2 pd2 H_Y H_Z F,
    hXY', hXZ', hsec, hsec.symm ▸ Real.log_pos (by norm_num), hF_sq,
    by rw [mem_frobeniusBall_iff, ← Matrix.frobenius_norm_sq_eq_sum_normSq, hF_sq]; norm_num⟩
end Papers.arxiv_2606_22301
