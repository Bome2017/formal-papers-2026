module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2610_06835.Fidelity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Sion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slater SDP strong duality and Sion's minimax theorem

This module establishes the convex optimization theorems from Section 2 of arXiv:2610.06835
("Distributional Quantum Query Complexity"):

* Slater's strong duality theorem for finite-dimensional Hermitian SDPs (`sdp_weak_duality`,
  `slater_primal`, `slater_dual`, corresponding to `thm:slater`).
* Sion's minimax theorem (`sion_minimax_ereal`, `sion_minimax_real`, corresponding to
  `thm:sion-minimax`).
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Slater's strong duality theorem for finite-dimensional Hermitian SDPs (`thm:slater`) -/

section SlaterSDP

/-- Hermitian part `(1/2)(S + Sᴴ)` of a complex square matrix. -/
private noncomputable def hermPart {κ : Type*} (S : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (2⁻¹ : ℂ) • (S + Sᴴ)

private theorem hermPart_isHermitian {κ : Type*} (S : Matrix κ κ ℂ) :
    (hermPart S).IsHermitian := by
  rw [Matrix.IsHermitian, hermPart, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm]
  have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [h2]

private theorem hermPart_of_isHermitian {κ : Type*} {S : Matrix κ κ ℂ} (hS : S.IsHermitian) :
    hermPart S = S := by
  rw [hermPart, hS.eq, ← two_smul ℂ S, smul_smul]
  norm_num

private theorem hermPart_add {κ : Type*} (S₁ S₂ : Matrix κ κ ℂ) :
    hermPart (S₁ + S₂) = hermPart S₁ + hermPart S₂ := by
  simp only [hermPart, conjTranspose_add, smul_add]; abel

private theorem hermPart_smul_real {κ : Type*} (r : ℝ) (S : Matrix κ κ ℂ) :
    hermPart ((r : ℂ) • S) = (r : ℂ) • hermPart S := by
  simp only [hermPart, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add,
    smul_smul, mul_comm]

private theorem continuous_hermPart {κ : Type*} :
    Continuous (hermPart : Matrix κ κ ℂ → Matrix κ κ ℂ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (fun S : Matrix κ κ ℂ => S i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous (fun S : Matrix κ κ ℂ => star (S j i)) :=
    Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  exact continuous_const.mul (h1.add h2)

/-- Openness of `{S | (M - hermPart S).PosDef}` for any matrix `M`. -/
private theorem isOpen_posDef_sub_hermPart {κ : Type*} [Finite κ] (M : Matrix κ κ ℂ) :
    IsOpen {S : Matrix κ κ ℂ | (M - hermPart S).PosDef} := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  rw [isOpen_iff_mem_nhds]
  intro S₀ hS₀
  let H := M - hermPart S₀
  have hH_pd : H.PosDef := hS₀
  by_cases hne : Nonempty κ
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH_pd.isHermitian.eigenvalues
      Finset.univ_nonempty
    let lam : ℝ := hH_pd.isHermitian.eigenvalues i₀
    have hlam_pos : 0 < lam := hH_pd.eigenvalues_pos i₀
    have hH_ge : (lam : ℂ) • (1 : Matrix κ κ ℂ) ≤ H := by
      let U := (star hH_pd.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)
      have hU : U ∈ unitaryGroup κ ℂ := (star hH_pd.isHermitian.eigenvectorUnitary).2
      have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
      have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      have hD : U * H * Uᴴ = Matrix.diagonal (fun i => (hH_pd.isHermitian.eigenvalues i : ℂ)) :=
        hH_pd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      have hsc : (lam : ℂ) • (1 : Matrix κ κ ℂ) = Matrix.diagonal fun _ : κ => (lam : ℂ) := by
        ext x y; by_cases hxy : x = y <;> simp [hxy]
      have hdiag_sub : Matrix.diagonal (fun i => (hH_pd.isHermitian.eigenvalues i : ℂ)) -
          Matrix.diagonal (fun _ : κ => (lam : ℂ)) =
          Matrix.diagonal (fun i => ((hH_pd.isHermitian.eigenvalues i - lam : ℝ) : ℂ)) := by
        ext x y; by_cases hxy : x = y <;> simp [hxy]
      rw [Matrix.le_iff]
      have hdiag : (U * (H - (lam : ℂ) • 1) * Uᴴ).PosSemidef := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hUU, hD, hsc, hdiag_sub, Matrix.posSemidef_diagonal_iff]
        intro i
        rw [Complex.zero_le_real]
        linarith [hi₀ i (Finset.mem_univ i)]
      have heq : Uᴴ * (U * (H - (lam : ℂ) • 1) * Uᴴ) * U = H - (lam : ℂ) • 1 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinv, Matrix.one_mul,
          Matrix.mul_assoc, hUinv, Matrix.mul_one]
      rw [← heq]
      exact hdiag.conjTranspose_mul_mul_same U
    have hcont : Continuous (fun S : Matrix κ κ ℂ => opNorm (hermPart (S - S₀))) :=
      continuous_opNorm.comp (continuous_hermPart.comp (continuous_id.sub continuous_const))
    have hopen : IsOpen {S : Matrix κ κ ℂ | opNorm (hermPart (S - S₀)) < lam / 2} :=
      isOpen_lt hcont continuous_const
    have hmem : S₀ ∈ {S : Matrix κ κ ℂ | opNorm (hermPart (S - S₀)) < lam / 2} := by
      simp [hermPart, opNorm_zero, hlam_pos]
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun S hop => ?_
    have hD_herm : (hermPart (S - S₀)).IsHermitian := hermPart_isHermitian _
    have hD_le : hermPart (S - S₀) ≤ ((lam / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) :=
      ((opNorm_le_iff_loewner hD_herm (by positivity)).mp hop.le).2
    have hsplit : M - hermPart S = ((lam / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) +
        (H - (lam : ℂ) • 1) + (((lam / 2 : ℝ) : ℂ) • 1 - hermPart (S - S₀)) := by
      have hsub : hermPart S - hermPart S₀ = hermPart (S - S₀) := by
        simp only [hermPart, sub_eq_add_neg, conjTranspose_add, conjTranspose_neg, smul_add,
          smul_neg]; abel
      have hlam_split : ((lam / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) +
          ((lam / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) = (lam : ℂ) • 1 := by
        rw [← add_smul, ← Complex.ofReal_add, add_halves]
      calc M - hermPart S = H - (hermPart S - hermPart S₀) := by dsimp only [H]; abel
        _ = H - hermPart (S - S₀) := by rw [hsub]
        _ = ((lam / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) + (H - (lam : ℂ) • 1) +
            (((lam / 2 : ℝ) : ℂ) • 1 - hermPart (S - S₀)) := by
              rw [← hlam_split]; abel
    have hpd1 : (((lam / 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨by simp; linarith, rfl⟩)
    have hpsd2 : (H - (lam : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hH_ge
    have hpsd3 : (((lam / 2 : ℝ) : ℂ) • 1 - hermPart (S - S₀)).PosSemidef := Matrix.le_iff.mp hD_le
    change (M - hermPart S).PosDef
    rw [hsplit]
    exact (hpd1.add_posSemidef hpsd2).add_posSemidef hpsd3
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    refine Filter.mem_of_superset Filter.univ_mem fun S _ => ?_
    change (M - hermPart S).PosDef
    have heq : M - hermPart S = M - hermPart S₀ := Subsingleton.elim _ _
    rwa [heq]

/-- Riesz representation of an `ℝ`-linear functional on Hermitian matrices via `hsInnerRe`. -/
private theorem exists_hermitian_riesz {κ : Type*} [Fintype κ] (g : Matrix κ κ ℂ →ₗ[ℝ] ℝ) :
    ∃ Y : Matrix κ κ ℂ, Y.IsHermitian ∧
      ∀ S : Matrix κ κ ℂ, S.IsHermitian → g S = hsInnerRe Y S := by
  classical
  let E : κ → κ → Matrix κ κ ℂ := fun i j => Matrix.single i j (1 : ℂ)
  let Rmat : κ → κ → Matrix κ κ ℂ := fun i j => E i j + E j i
  let Imat : κ → κ → Matrix κ κ ℂ := fun i j => Complex.I • E i j - Complex.I • E j i
  let Y : Matrix κ κ ℂ := Matrix.of fun i j =>
    ((1 / 2 : ℝ) * g (Rmat i j) : ℂ) + ((1 / 2 : ℝ) * g (Imat i j) : ℂ) * Complex.I
  have hY_herm : Y.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, Y, Matrix.of_apply, Complex.star_def, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    have hR : Rmat j i = Rmat i j := by simp [Rmat, add_comm]
    have hI : Imat j i = -Imat i j := by simp [Imat]
    rw [hR, hI, map_neg]
    push_cast; ring
  refine ⟨Y, hY_herm, fun S hS => ?_⟩
  have hdecomp : S = ∑ i : κ, ∑ j : κ,
      (((1 / 2 : ℝ) * (S i j).re) • Rmat i j + ((1 / 2 : ℝ) * (S i j).im) • Imat i j) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Rmat, Imat, E,
      Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    have hSji : S y x = star (S x y) := by
      have := congrFun (congrFun hS.eq y) x
      simpa [conjTranspose_apply] using this.symm
    have h1 : ∀ i j : κ,
        (((1 / 2 : ℝ) * (S i j).re : ℂ) *
            ((if i = x ∧ j = y then (1 : ℂ) else 0) + (if j = x ∧ i = y then 1 else 0)) +
          ((1 / 2 : ℝ) * (S i j).im : ℂ) *
            (Complex.I * (if i = x ∧ j = y then 1 else 0) -
              Complex.I * (if j = x ∧ i = y then 1 else 0))) =
        (if i = x ∧ j = y then ((1 / 2 : ℝ) : ℂ) * S x y else 0) +
        (if j = x ∧ i = y then ((1 / 2 : ℝ) : ℂ) * star (S y x) else 0) := fun i j => by
      by_cases hxy : i = x ∧ j = y
      · rcases hxy with ⟨rfl, rfl⟩
        by_cases hji : j = i
        · subst hji
          simp only [and_self, ↓reduceIte, mul_one, sub_self, mul_zero, add_zero]
          have him : (S j j).im = 0 := by
            have := congrArg Complex.im hSji
            simp only [Complex.star_def, Complex.conj_im] at this
            linarith
          apply Complex.ext <;> simp [him]; ring
        · have hne : ¬(j = i ∧ i = j) := fun h => hji h.1
          simp only [and_self, ↓reduceIte, hne, add_zero, mul_one, mul_zero, sub_zero]
          apply Complex.ext <;> simp
      · by_cases hyx : j = x ∧ i = y
        · rcases hyx with ⟨rfl, rfl⟩
          simp only [hxy, ↓reduceIte, zero_add, mul_zero, zero_sub]
          apply Complex.ext <;> simp
        · simp [hxy, hyx]
    have hsum_congr : (∑ i : κ, ∑ j : κ,
        ((((1 / 2 : ℝ) * (S i j).re : ℂ) *
            ((if i = x ∧ j = y then (1 : ℂ) else 0) + (if j = x ∧ i = y then 1 else 0)) +
          ((1 / 2 : ℝ) * (S i j).im : ℂ) *
            (Complex.I * (if i = x ∧ j = y then 1 else 0) -
              Complex.I * (if j = x ∧ i = y then 1 else 0))))) =
        (∑ i : κ, ∑ j : κ, if i = x ∧ j = y then ((1 / 2 : ℝ) : ℂ) * S x y else 0) +
        (∑ i : κ, ∑ j : κ, if j = x ∧ i = y then ((1 / 2 : ℝ) : ℂ) * star (S y x) else 0) := by
      calc (∑ i : κ, ∑ j : κ, _) = ∑ i : κ, ∑ j : κ,
            ((if i = x ∧ j = y then ((1 / 2 : ℝ) : ℂ) * S x y else 0) +
             (if j = x ∧ i = y then ((1 / 2 : ℝ) : ℂ) * star (S y x) else 0)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hsum_congr]
    have hsum1 : (∑ i : κ, ∑ j : κ, if i = x ∧ j = y then ((1 / 2 : ℝ) : ℂ) * S x y else 0) =
        ((1 / 2 : ℝ) : ℂ) * S x y := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro j _ hjy; simp [hjy]
        · intro hy; exact (hy (Finset.mem_univ y)).elim
      · intro i _ hix; refine Finset.sum_eq_zero fun j _ => by simp [hix]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hsum2 : (∑ i : κ, ∑ j : κ,
        if j = x ∧ i = y then ((1 / 2 : ℝ) : ℂ) * star (S y x) else 0) =
        ((1 / 2 : ℝ) : ℂ) * star (S y x) := by
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro j _ hjx; simp [hjx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro i _ hiy; refine Finset.sum_eq_zero fun j _ => by simp [hiy]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    rw [hsum1, hsum2, hSji, star_star, ← add_mul]
    norm_num
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [hsInnerRe_def, hsInner_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Y, Matrix.of_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  ring

/-- A Hermitian matrix `M` with `hsInnerRe M P ≥ 0` for every PSD `P` is itself PSD. -/
private theorem posSemidef_of_forall_hsInnerRe_nonneg {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian)
    (hge : ∀ P : Matrix κ κ ℂ, P.PosSemidef → 0 ≤ hsInnerRe M P) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun x => ?_⟩
  let u : EuclideanSpace ℂ κ := WithLp.toLp 2 x
  have hP := hge (pureState u) (posSemidef_pureState u)
  have hval : star x ⬝ᵥ (M *ᵥ x) = hsInner M (pureState u) := by
    rw [hsInner_def, hM.eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Pi.star_apply, u]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval, hsInner_eq_ofReal_hsInnerRe hM (posSemidef_pureState u).isHermitian]
  exact Complex.nonneg_iff.mpr ⟨hP, rfl⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weak duality for finite-dimensional Hermitian SDPs. -/
theorem sdp_weak_duality {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (E : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ) (E_adj : Matrix κ κ ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hadj : ∀ X Y, hsInnerRe (E X) Y = hsInnerRe X (E_adj Y))
    {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ}
    (hX : X.PosSemidef) (hEX : B ≤ E X)
    (hY : Y.PosSemidef) (hEY : E_adj Y ≤ A) :
    hsInnerRe B Y ≤ hsInnerRe A X := by
  calc hsInnerRe B Y ≤ hsInnerRe (E X) Y := hsInnerRe_mono_left hEX hY
    _ = hsInnerRe X (E_adj Y) := hadj X Y
    _ ≤ hsInnerRe X A := hsInnerRe_mono_right hX hEY
    _ = hsInnerRe A X := hsInnerRe_symm X A

/-- Theorem 2.12 (`thm:slater`, primal Slater condition):
If the primal SDP `p = inf { ⟨A, X⟩ | X ⪰ 0, E(X) ⪰ B }` is bounded below and admits a strictly
feasible point `X₀ ≻ 0` with `E(X₀) - B ≻ 0`, then strong duality holds (`p = d`) and the dual
supremum `d = sup { ⟨B, Y⟩ | Y ⪰ 0, E*(Y) ⪯ A }` is attained. -/
theorem slater_primal {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ) (E_adj : Matrix κ κ ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hE_herm : ∀ X, X.IsHermitian → (E X).IsHermitian)
    (hE_adj_herm : ∀ Y, Y.IsHermitian → (E_adj Y).IsHermitian)
    (hadj : ∀ X Y, hsInnerRe (E X) Y = hsInnerRe X (E_adj Y))
    (hSlater : ∃ X₀ : Matrix ι ι ℂ, X₀.PosDef ∧ (E X₀ - B).PosDef)
    (hbdd : BddBelow {v : ℝ | ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ B ≤ E X ∧ v = hsInnerRe A X}) :
    let primalSet : Set ℝ :=
      {v : ℝ | ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ B ≤ E X ∧ v = hsInnerRe A X}
    let dualSet : Set ℝ :=
      {v : ℝ | ∃ Y : Matrix κ κ ℂ, Y.PosSemidef ∧ E_adj Y ≤ A ∧ v = hsInnerRe B Y}
    sInf primalSet = sSup dualSet ∧
      ∃ Y : Matrix κ κ ℂ, Y.PosSemidef ∧ E_adj Y ≤ A ∧ hsInnerRe B Y = sInf primalSet := by
  intro primalSet dualSet
  classical
  obtain ⟨X₀, hX₀_pd, hEX₀_pd⟩ := hSlater
  have hprimal_ne : primalSet.Nonempty :=
    ⟨hsInnerRe A X₀, X₀, hX₀_pd.posSemidef, Matrix.le_iff.mpr hEX₀_pd.posSemidef, rfl⟩
  set p : ℝ := sInf primalSet
  let K : Set (ℝ × Matrix κ κ ℂ) :=
    {q | ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ hsInnerRe A X < q.1 ∧
      (E X - B - hermPart q.2).PosDef}
  have hK_conv : Convex ℝ K := by
    rintro ⟨t₁, S₁⟩ ⟨X₁, hX₁, ht₁, hS₁⟩ ⟨t₂, S₂⟩ ⟨X₂, hX₂, ht₂, hS₂⟩ a b ha hb hab
    let X := (a : ℂ) • X₁ + (b : ℂ) • X₂
    have ha_c : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, rfl⟩
    have hb_c : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨hb, rfl⟩
    have hX_psd : X.PosSemidef := (hX₁.smul ha_c).add (hX₂.smul hb_c)
    have hAX : hsInnerRe A X = a * hsInnerRe A X₁ + b * hsInnerRe A X₂ := by
      dsimp only [X]
      rw [hsInnerRe_def, hsInner_add_right, hsInner_smul_right, hsInner_smul_right, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im]
      simp only [hsInnerRe_def]; ring
    have ht_lt : hsInnerRe A X < a * t₁ + b * t₂ := by
      rw [hAX]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; linarith
        · nlinarith
    have hEX_eq : E X - B - hermPart (a • S₁ + b • S₂) =
        (a : ℂ) • (E X₁ - B - hermPart S₁) + (b : ℂ) • (E X₂ - B - hermPart S₂) := by
      have hEX : E X = (a : ℂ) • E X₁ + (b : ℂ) • E X₂ := by
        change E (a • X₁ + b • X₂) = a • E X₁ + b • E X₂
        rw [map_add, map_smul, map_smul]
      have hHS : hermPart (a • S₁ + b • S₂) = (a : ℂ) • hermPart S₁ + (b : ℂ) • hermPart S₂ := by
        change hermPart ((a : ℂ) • S₁ + (b : ℂ) • S₂) = _
        rw [hermPart_add, hermPart_smul_real, hermPart_smul_real]
      rw [hEX, hHS]
      have hB_split : (a : ℂ) • B + (b : ℂ) • B = B := by
        rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
      simp only [smul_sub]
      calc (a : ℂ) • E X₁ + (b : ℂ) • E X₂ - B - ((a : ℂ) • hermPart S₁ + (b : ℂ) • hermPart S₂)
          = (a : ℂ) • E X₁ + (b : ℂ) • E X₂ - ((a : ℂ) • B + (b : ℂ) • B) -
            ((a : ℂ) • hermPart S₁ + (b : ℂ) • hermPart S₂) := by rw [hB_split]
        _ = (a : ℂ) • E X₁ - (a : ℂ) • B - (a : ℂ) • hermPart S₁ +
            ((b : ℂ) • E X₂ - (b : ℂ) • B - (b : ℂ) • hermPart S₂) := by abel
    have hS_pd : (E X - B - hermPart (a • S₁ + b • S₂)).PosDef := by
      rw [hEX_eq]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hS₂
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hS₁
        · have ha_pos_c : (0 : ℂ) < (a : ℂ) := Complex.lt_def.mpr ⟨ha_pos, rfl⟩
          have hb_pos_c : (0 : ℂ) < (b : ℂ) := Complex.lt_def.mpr ⟨hb_pos, rfl⟩
          exact (hS₁.smul ha_pos_c).add (hS₂.smul hb_pos_c)
    exact ⟨X, hX_psd, ht_lt, hS_pd⟩
  have hK_open : IsOpen K := by
    have hK_eq : K = ⋃ X ∈ {X : Matrix ι ι ℂ | X.PosSemidef},
        Set.Ioi (hsInnerRe A X) ×ˢ {S : Matrix κ κ ℂ | (E X - B - hermPart S).PosDef} := by
      ext ⟨t, S⟩
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi]
      exact ⟨fun ⟨X, h1, h2, h3⟩ => ⟨X, h1, h2, h3⟩, fun ⟨X, h1, h2, h3⟩ => ⟨X, h1, h2, h3⟩⟩
    rw [hK_eq]
    refine isOpen_biUnion fun X _ => isOpen_Ioi.prod (isOpen_posDef_sub_hermPart (E X - B))
  have hnot : (p, (0 : Matrix κ κ ℂ)) ∉ K := by
    rintro ⟨X, hX, ht, hS⟩
    have hS0 : (E X - B).PosDef := by simpa [hermPart] using hS
    have hmem : hsInnerRe A X ∈ primalSet := ⟨X, hX, Matrix.le_iff.mpr hS0.posSemidef, rfl⟩
    exact not_lt_of_ge (csInf_le hbdd hmem) ht
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv hK_open hnot
  let α : ℝ := f (1, 0)
  let g : Matrix κ κ ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun S => -f (0, S)
      map_add' := fun S₁ S₂ => by
        have h : ((0 : ℝ), S₁ + S₂) = ((0 : ℝ), S₁) + ((0 : ℝ), S₂) := by simp
        rw [h, map_add]; ring
      map_smul' := fun r S => by
        have h : ((0 : ℝ), r • S) = r • ((0 : ℝ), S) := by simp
        rw [h, map_smul]; simp }
  obtain ⟨Y₀, hY₀_herm, hY₀_eq⟩ := exists_hermitian_riesz g
  have hf_decomp : ∀ (t : ℝ) (S : Matrix κ κ ℂ), S.IsHermitian →
      f (t, S) = α * t - hsInnerRe Y₀ S := by
    intro t S hS
    have hsplit : (t, S) = t • ((1 : ℝ), (0 : Matrix κ κ ℂ)) + (0, S) := by simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm t]
    have hg : -f (0, S) = hsInnerRe Y₀ S := hY₀_eq S hS
    linarith
  have hsep : ∀ (t : ℝ) (S : Matrix κ κ ℂ), S.IsHermitian → (t, S) ∈ K →
      α * p < α * t - hsInnerRe Y₀ S := by
    intro t S hS hmem
    have h := hf (t, S) hmem
    rw [hf_decomp p 0 Matrix.isHermitian_zero, hf_decomp t S hS] at h
    simpa [hsInnerRe_def, hsInner_def] using h
  -- From Slater point `X₀`: `(hsInnerRe A X₀ + 1, 0) ∈ K`, so `α * (hsInnerRe A X₀ + 1 - p) > 0`.
  have hX₀_mem : (hsInnerRe A X₀ + 1, (0 : Matrix κ κ ℂ)) ∈ K :=
    ⟨X₀, hX₀_pd.posSemidef, by linarith, by simpa [hermPart] using hEX₀_pd⟩
  have hα_pos : 0 < α := by
    have h1 := hsep (hsInnerRe A X₀ + 1) 0 Matrix.isHermitian_zero hX₀_mem
    have h2 : p ≤ hsInnerRe A X₀ :=
      csInf_le hbdd ⟨X₀, hX₀_pd.posSemidef, Matrix.le_iff.mpr hEX₀_pd.posSemidef, rfl⟩
    have h0 : hsInnerRe Y₀ 0 = 0 := by simp [hsInnerRe_def, hsInner_def]
    rw [h0, sub_zero] at h1
    nlinarith
  -- Show `Y₀` is PSD by taking `S = -r • P` for any `P ≥ 0` and letting `r → ∞`.
  have hY₀_psd : Y₀.PosSemidef := by
    apply posSemidef_of_forall_hsInnerRe_nonneg hY₀_herm
    intro P hP
    by_contra hneg
    push Not at hneg
    let r : ℝ := (α * (hsInnerRe A X₀ + 1 - p) + 1) / (-hsInnerRe Y₀ P)
    have hr_pos : 0 < r := by
      have hnum : 0 < α * (hsInnerRe A X₀ + 1 - p) + 1 := by
        have h2 : p ≤ hsInnerRe A X₀ :=
          csInf_le hbdd ⟨X₀, hX₀_pd.posSemidef, Matrix.le_iff.mpr hEX₀_pd.posSemidef, rfl⟩
        nlinarith
      exact div_pos hnum (by linarith)
    let S : Matrix κ κ ℂ := -((r : ℂ) • P)
    have hS_herm : S.IsHermitian :=
      (hP.smul (Complex.nonneg_iff.mpr ⟨hr_pos.le, rfl⟩)).isHermitian.neg
    have hS_mem : (hsInnerRe A X₀ + 1, S) ∈ K := by
      refine ⟨X₀, hX₀_pd.posSemidef, by linarith, ?_⟩
      rw [hermPart_of_isHermitian hS_herm]
      have : E X₀ - B - S = (E X₀ - B) + (r : ℂ) • P := by dsimp only [S]; abel
      rw [this]
      exact hEX₀_pd.add_posSemidef (hP.smul (Complex.nonneg_iff.mpr ⟨hr_pos.le, rfl⟩))
    have h1 := hsep (hsInnerRe A X₀ + 1) S hS_herm hS_mem
    have hYS : hsInnerRe Y₀ S = -r * hsInnerRe Y₀ P := by
      dsimp only [S, hsInnerRe_def]
      rw [hsInner_def, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
        Complex.neg_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp only [hsInner_def]; ring
    rw [hYS] at h1
    have hrmul : r * (-hsInnerRe Y₀ P) = α * (hsInnerRe A X₀ + 1 - p) + 1 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  -- Normalize `Y = α⁻¹ • Y₀`.
  let Y : Matrix κ κ ℂ := ((α⁻¹ : ℝ) : ℂ) • Y₀
  have hY_psd : Y.PosSemidef :=
    hY₀_psd.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hα_pos.le, rfl⟩)
  -- Master inequality: for every `X ≥ 0`, `p ≤ hsInnerRe A X - hsInnerRe Y (E X - B)`.
  have hmaster : ∀ X : Matrix ι ι ℂ, X.PosSemidef →
      p ≤ hsInnerRe A X - hsInnerRe Y (E X - B) := by
    intro X hX
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := ε / (1 + (Y.trace.re + 1))
    have hYtr : 0 ≤ Y.trace.re := (Complex.nonneg_iff.mp hY_psd.trace_nonneg).1
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    let S : Matrix κ κ ℂ := E X - B - (δ : ℂ) • (1 : Matrix κ κ ℂ)
    have hS_herm : S.IsHermitian :=
      ((hE_herm X hX.isHermitian).sub hB).sub
        (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hδ_pos.le, rfl⟩)).isHermitian
    have hmem : (hsInnerRe A X + δ, S) ∈ K := by
      refine ⟨X, hX, by linarith, ?_⟩
      rw [hermPart_of_isHermitian hS_herm]
      have : E X - B - S = (δ : ℂ) • (1 : Matrix κ κ ℂ) := by dsimp only [S]; abel
      rw [this]
      exact Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨hδ_pos, rfl⟩)
    have h1 := hsep (hsInnerRe A X + δ) S hS_herm hmem
    have hYS : hsInnerRe Y₀ S = α * hsInnerRe Y S := by
      dsimp only [Y, hsInnerRe_def, hsInner_def]
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have hmul : α * (α⁻¹ * (Y₀ᴴ * S).trace.re) = (Y₀ᴴ * S).trace.re := by
        rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
      linarith
    rw [hYS] at h1
    have h2 : p < hsInnerRe A X + δ - hsInnerRe Y S := by nlinarith
    have hYS_exp : hsInnerRe Y S = hsInnerRe Y (E X - B) - δ * Y.trace.re := by
      dsimp only [S, hsInnerRe_def]
      rw [hsInner_sub_right, hsInner_smul_right, hsInner_def, hsInner_def, hY_psd.isHermitian.eq,
        Matrix.mul_one, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hYS_exp] at h2
    have hδ_bound : δ * (1 + Y.trace.re) ≤ ε := by
      dsimp only [δ]
      calc ε / (1 + (Y.trace.re + 1)) * (1 + Y.trace.re)
          ≤ ε / (1 + (Y.trace.re + 1)) * (1 + (Y.trace.re + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    linarith
  -- Dual feasibility: `E_adj Y ≤ A`.
  have hY_feas : E_adj Y ≤ A := by
    rw [Matrix.le_iff]
    apply posSemidef_of_forall_hsInnerRe_nonneg (hA.sub (hE_adj_herm Y hY_psd.isHermitian))
    intro X hX
    by_contra hneg
    push Not at hneg
    have hlin : ∀ r : ℝ, 0 ≤ r →
        p ≤ r * hsInnerRe (A - E_adj Y) X + hsInnerRe B Y := fun r hr => by
      have hm := hmaster ((r : ℂ) • X) (hX.smul (Complex.nonneg_iff.mpr ⟨hr, rfl⟩))
      have hAX : hsInnerRe A ((r : ℂ) • X) = r * hsInnerRe A X := by
        rw [hsInnerRe_def, hsInner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simp [hsInnerRe_def]
      have hEX : E ((r : ℂ) • X) = (r : ℂ) • E X := by
        change E (r • X) = r • E X; rw [map_smul]
      have hYEB : hsInnerRe Y (E ((r : ℂ) • X) - B) =
          r * hsInnerRe (E_adj Y) X - hsInnerRe B Y := by
        rw [hEX, hsInnerRe_def, hsInner_sub_right, hsInner_smul_right, Complex.sub_re,
          Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : (hsInner Y (E X)).re = hsInnerRe (E_adj Y) X := by
          rw [← hsInnerRe_def, hsInnerRe_symm, hadj, hsInnerRe_symm]
        have h2 : (hsInner Y B).re = hsInnerRe B Y := hsInnerRe_symm Y B
        rw [h1, h2]
      have hdiff : hsInnerRe (A - E_adj Y) X = hsInnerRe A X - hsInnerRe (E_adj Y) X := by
        rw [hsInnerRe_def, hsInner_sub_left, Complex.sub_re]; rfl
      rw [hAX, hYEB] at hm
      rw [hdiff, mul_sub]
      linarith
    let r : ℝ := (|p| + |hsInnerRe B Y| + 1) / (-hsInnerRe (A - E_adj Y) X)
    have hr : 0 ≤ r := div_nonneg (by positivity) (by linarith)
    have h1 := hlin r hr
    have hmul : r * (-hsInnerRe (A - E_adj Y) X) = |p| + |hsInnerRe B Y| + 1 :=
      div_mul_cancel₀ _ (by linarith)
    have hp_le : -p ≤ |p| := neg_le_abs p
    have hBY_le : hsInnerRe B Y ≤ |hsInnerRe B Y| := le_abs_self _
    linarith
  -- Dual optimality: take `X = 0` in `hmaster`.
  have hY_ge : p ≤ hsInnerRe B Y := by
    have hm := hmaster 0 Matrix.PosSemidef.zero
    have hE0 : E 0 = 0 := map_zero E
    have hA0 : hsInnerRe A 0 = 0 := by simp [hsInnerRe_def, hsInner_def]
    have hYB : hsInnerRe Y (0 - B) = -hsInnerRe B Y := by
      rw [zero_sub, hsInnerRe_def, hsInner_def, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re,
        ← hsInner_def, ← hsInnerRe_def, hsInnerRe_symm]
    rw [hE0, hA0, hYB] at hm
    linarith
  have hY_le : hsInnerRe B Y ≤ p := by
    refine le_csInf hprimal_ne ?_
    rintro _ ⟨X, hX, hEX, rfl⟩
    exact sdp_weak_duality E E_adj hadj hX hEX hY_psd hY_feas
  have hY_eq : hsInnerRe B Y = p := le_antisymm hY_le hY_ge
  have hdual_ne : dualSet.Nonempty := ⟨hsInnerRe B Y, Y, hY_psd, hY_feas, rfl⟩
  have hdual_ub : ∀ v ∈ dualSet, v ≤ p := by
    rintro _ ⟨Y', hY', hEY', rfl⟩
    refine le_csInf hprimal_ne ?_
    rintro _ ⟨X, hX, hEX, rfl⟩
    exact sdp_weak_duality E E_adj hadj hX hEX hY' hEY'
  have hpd_eq : p = sSup dualSet := by
    apply le_antisymm
    · rw [← hY_eq]
      exact le_csSup ⟨p, hdual_ub⟩ ⟨Y, hY_psd, hY_feas, rfl⟩
    · exact csSup_le hdual_ne hdual_ub
  exact ⟨hpd_eq, Y, hY_psd, hY_feas, hY_eq⟩

/-- Theorem 2.12 (`thm:slater`, dual Slater condition):
If the dual SDP `d = sup { ⟨B, Y⟩ | Y ⪰ 0, E*(Y) ⪯ A }` is bounded above and admits a strictly
feasible point `Y₀ ≻ 0` with `A - E*(Y₀) ≻ 0`, then strong duality holds (`p = d`) and the primal
infimum `p = inf { ⟨A, X⟩ | X ⪰ 0, E(X) ⪰ B }` is attained. -/
theorem slater_dual {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ) (E_adj : Matrix κ κ ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hE_herm : ∀ X, X.IsHermitian → (E X).IsHermitian)
    (hE_adj_herm : ∀ Y, Y.IsHermitian → (E_adj Y).IsHermitian)
    (hadj : ∀ X Y, hsInnerRe (E X) Y = hsInnerRe X (E_adj Y))
    (hSlater : ∃ Y₀ : Matrix κ κ ℂ, Y₀.PosDef ∧ (A - E_adj Y₀).PosDef)
    (hbdd : BddAbove {v : ℝ | ∃ Y : Matrix κ κ ℂ, Y.PosSemidef ∧ E_adj Y ≤ A ∧
      v = hsInnerRe B Y}) :
    let primalSet : Set ℝ :=
      {v : ℝ | ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ B ≤ E X ∧ v = hsInnerRe A X}
    let dualSet : Set ℝ :=
      {v : ℝ | ∃ Y : Matrix κ κ ℂ, Y.PosSemidef ∧ E_adj Y ≤ A ∧ v = hsInnerRe B Y}
    sInf primalSet = sSup dualSet ∧
      ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ B ≤ E X ∧ hsInnerRe A X = sSup dualSet := by
  intro primalSet dualSet
  have hadj' : ∀ Y X, hsInnerRe ((-E_adj) Y) X = hsInnerRe Y ((-E) X) := by
    intro Y X
    have h1 : hsInnerRe ((-E_adj) Y) X = -hsInnerRe (E_adj Y) X := by
      simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
    have h2 : hsInnerRe Y ((-E) X) = -hsInnerRe Y (E X) := by
      simp [hsInnerRe_def, hsInner_def]
    rw [h1, h2, neg_inj]
    exact (hsInnerRe_symm (E_adj Y) X).trans ((hadj X Y).symm.trans (hsInnerRe_symm (E X) Y))
  have hSlater' : ∃ Y₀ : Matrix κ κ ℂ, Y₀.PosDef ∧ ((-E_adj) Y₀ - (-A)).PosDef := by
    obtain ⟨Y₀, hY₀, hA0⟩ := hSlater
    refine ⟨Y₀, hY₀, ?_⟩
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hA0
  have hbdd' : BddBelow {v : ℝ | ∃ Y : Matrix κ κ ℂ, Y.PosSemidef ∧
      (-A) ≤ (-E_adj) Y ∧ v = hsInnerRe (-B) Y} := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-M, ?_⟩
    rintro v ⟨Y, hY, hle, rfl⟩
    have hle' : E_adj Y ≤ A := by
      rw [LinearMap.neg_apply, neg_le_neg_iff] at hle; exact hle
    have hneg : hsInnerRe (-B) Y = -hsInnerRe B Y := by
      simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
    rw [hneg]
    exact neg_le_neg (hM ⟨Y, hY, hle', rfl⟩)
  obtain ⟨heq', X, hX_psd, hEX', hAX'⟩ :=
    slater_primal hB.neg hA.neg (-E_adj) (-E)
      (fun Y hY => (hE_adj_herm Y hY).neg) (fun X hX => (hE_herm X hX).neg)
      hadj' hSlater' hbdd'
  have hEX : B ≤ E X := by
    rw [LinearMap.neg_apply, neg_le_neg_iff] at hEX'; exact hEX'
  have hPset : {v : ℝ | ∃ Y : Matrix κ κ ℂ, Y.PosSemidef ∧ (-A) ≤ (-E_adj) Y ∧
      v = hsInnerRe (-B) Y} = Neg.neg '' dualSet := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, dualSet]
    constructor
    · rintro ⟨Y, hY, hle, rfl⟩
      refine ⟨hsInnerRe B Y, ⟨Y, hY, ?_, rfl⟩, ?_⟩
      · rw [LinearMap.neg_apply, neg_le_neg_iff] at hle; exact hle
      · simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
    · rintro ⟨_, ⟨Y, hY, hle, rfl⟩, rfl⟩
      refine ⟨Y, hY, ?_, ?_⟩
      · rw [LinearMap.neg_apply, neg_le_neg_iff]; exact hle
      · simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
  have hDset : {v : ℝ | ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ (-E) X ≤ -B ∧
      v = hsInnerRe (-A) X} = Neg.neg '' primalSet := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, primalSet]
    constructor
    · rintro ⟨X', hX', hle, rfl⟩
      refine ⟨hsInnerRe A X', ⟨X', hX', ?_, rfl⟩, ?_⟩
      · rw [LinearMap.neg_apply, neg_le_neg_iff] at hle; exact hle
      · simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
    · rintro ⟨_, ⟨X', hX', hle, rfl⟩, rfl⟩
      refine ⟨X', hX', ?_, ?_⟩
      · rw [LinearMap.neg_apply, neg_le_neg_iff]; exact hle
      · simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
  have hsInf_neg_img : ∀ S : Set ℝ, sInf (Neg.neg '' S) = -sSup S := fun S => by
    by_cases hne : S.Nonempty
    · by_cases hba : BddAbove S
      · have hne' : (Neg.neg '' S).Nonempty := hne.image Neg.neg
        have hbb' : BddBelow (Neg.neg '' S) := by
          obtain ⟨M, hM⟩ := hba
          exact ⟨-M, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hM hy)⟩
        apply le_antisymm
        · rw [le_neg]
          refine csSup_le hne fun y hy => ?_
          rw [le_neg]; exact csInf_le hbb' ⟨y, hy, rfl⟩
        · refine le_csInf hne' ?_
          rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (le_csSup hba hy)
      · have hnb : ¬BddBelow (Neg.neg '' S) := by
          rintro ⟨m, hm⟩; apply hba
          exact ⟨-m, fun y hy => by have := hm ⟨y, hy, rfl⟩; linarith⟩
        rw [Real.sInf_of_not_bddBelow hnb, Real.sSup_of_not_bddAbove hba, neg_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty, Real.sSup_empty,
        neg_zero]
  have hsSup_neg_img : ∀ S : Set ℝ, sSup (Neg.neg '' S) = -sInf S := fun S => by
    have h := hsInf_neg_img (Neg.neg '' S)
    have hinv : Neg.neg '' (Neg.neg '' S) = S := by
      ext x; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx => ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩
    rw [hinv] at h
    linarith
  rw [hPset, hDset, hsInf_neg_img, hsSup_neg_img] at heq'
  rw [hPset, hsInf_neg_img] at hAX'
  have hAX_neg : hsInnerRe (-A) X = -hsInnerRe A X := by
    simp [hsInnerRe_def, hsInner_def, conjTranspose_neg]
  rw [hAX_neg] at hAX'
  exact ⟨by linarith, X, hX_psd, hEX, by linarith⟩

end SlaterSDP

/-! ### Sion's minimax theorem (`thm:sion-minimax`) -/

section SionWrapper

variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Theorem 2.11 (`thm:sion-minimax`, `EReal` form): for nonempty convex `L ⊆ E` (compact) and
nonempty convex `K ⊆ F`, if `f(·, y)` is upper semicontinuous and quasiconcave on `L` and
`f(x, ·)` is lower semicontinuous and quasiconvex on `K`, then
`⨆ x ∈ L, ⨅ y ∈ K, (f x y : EReal) = ⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal)`. -/
theorem sion_minimax_ereal {L : Set E} {K : Set F} {f : E → F → ℝ}
    (hne_L : L.Nonempty) (hc_L : Convex ℝ L) (hk_L : IsCompact L)
    (hc_K : Convex ℝ K)
    (hL_usc : ∀ y ∈ K, UpperSemicontinuousOn (fun x => f x y) L)
    (hL_qc : ∀ y ∈ K, QuasiconcaveOn ℝ L (fun x => f x y))
    (hK_lsc : ∀ x ∈ L, LowerSemicontinuousOn (fun y => f x y) K)
    (hK_qx : ∀ x ∈ L, QuasiconvexOn ℝ K (fun y => f x y)) :
    (⨆ x ∈ L, ⨅ y ∈ K, (f x y : EReal)) = ⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal) := by
  let g : E → F → EReal := fun x y => ((-f x y : ℝ) : EReal)
  have hg_lsc : ∀ y ∈ K, LowerSemicontinuousOn (fun x => g x y) L := fun y hy => by
    have h1 : LowerSemicontinuousOn (fun x => -f x y) L := (hL_usc y hy).neg
    exact (EReal.continuous_coe_iff.mpr continuous_id).comp_lowerSemicontinuousOn h1
      EReal.coe_strictMono.monotone
  have hg_qx : ∀ y ∈ K, QuasiconvexOn ℝ L (fun x => g x y) := fun y hy r => by
    cases r with
    | bot =>
      have hset : {x ∈ L | g x y ≤ ⊥} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _; exact EReal.bot_lt_coe _
      rw [hset]; exact convex_empty
    | coe r =>
      have hset : {x ∈ L | g x y ≤ (r : EReal)} = {x ∈ L | -r ≤ f x y} := by
        ext x; simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff, neg_le]
      rw [hset]; exact hL_qc y hy (-r)
    | top =>
      have hset : {x ∈ L | g x y ≤ ⊤} = L := by
        ext x; simp
      rw [hset]; exact hc_L
  have hg_usc : ∀ x ∈ L, UpperSemicontinuousOn (fun y => g x y) K := fun x hx => by
    have h1 : UpperSemicontinuousOn (fun y => -f x y) K := (hK_lsc x hx).neg
    exact (EReal.continuous_coe_iff.mpr continuous_id).comp_upperSemicontinuousOn h1
      EReal.coe_strictMono.monotone
  have hg_qc : ∀ x ∈ L, QuasiconcaveOn ℝ K (fun y => g x y) := fun x hx r => by
    cases r with
    | bot =>
      have hset : {y ∈ K | ⊥ ≤ g x y} = K := by
        ext y; simp
      rw [hset]; exact hc_K
    | coe r =>
      have hset : {y ∈ K | (r : EReal) ≤ g x y} = {y ∈ K | f x y ≤ -r} := by
        ext y; simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff, le_neg]
      rw [hset]; exact hK_qx x hx (-r)
    | top =>
      have hset : {y ∈ K | ⊤ ≤ g x y} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _; exact EReal.coe_lt_top _
      rw [hset]; exact convex_empty
  have hmin := Sion.minimax' hne_L hc_L hk_L hg_lsc hg_qx hc_K hg_usc hg_qc
  have hneg_le : ∀ a b : EReal, -a ≤ b ↔ -b ≤ a := fun a b => by
    rw [← EReal.neg_le_neg_iff, neg_neg]
  have hle_neg : ∀ a b : EReal, a ≤ -b ↔ b ≤ -a := fun a b => by
    rw [← EReal.neg_le_neg_iff, neg_neg]
  have hneg_iInf_E : ∀ h : E → EReal, -(⨅ a ∈ L, h a) = ⨆ a ∈ L, -h a := fun h => by
    apply le_antisymm
    · rw [hneg_le]; refine le_iInf₂ fun a ha => ?_
      rw [hneg_le]; exact le_iSup₂_of_le a ha le_rfl
    · refine iSup₂_le fun a ha => EReal.neg_le_neg_iff.mpr (iInf₂_le a ha)
  have hneg_iSup_F : ∀ h : F → EReal, -(⨆ a ∈ K, h a) = ⨅ a ∈ K, -h a := fun h => by
    apply le_antisymm
    · refine le_iInf₂ fun a ha => EReal.neg_le_neg_iff.mpr (le_iSup₂_of_le a ha le_rfl)
    · rw [hle_neg]; refine iSup₂_le fun a ha => ?_
      rw [hle_neg]; exact iInf₂_le a ha
  have hneg_eq := congrArg Neg.neg hmin
  have hL : -(⨅ x ∈ L, ⨆ y ∈ K, g x y) = ⨆ x ∈ L, ⨅ y ∈ K, (f x y : EReal) := by
    rw [hneg_iInf_E]; refine iSup_congr fun x => iSup_congr fun _ => ?_
    rw [hneg_iSup_F]; refine iInf_congr fun y => iInf_congr fun _ => ?_
    simp [g]
  have hR : -(⨆ y ∈ K, ⨅ x ∈ L, g x y) = ⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal) := by
    rw [hneg_iSup_F]; refine iInf_congr fun y => iInf_congr fun _ => ?_
    rw [hneg_iInf_E]; refine iSup_congr fun x => iSup_congr fun _ => ?_
    simp [g]
  rw [← hL, ← hR]
  exact hneg_eq

/-- Theorem 2.11 (`thm:sion-minimax`, real-valued form with attainment of the outer maximum):
under the hypotheses of `sion_minimax_ereal` with `K` nonempty and `f` bounded below on `L × K`
at some point `x₀ ∈ L`, the outer maximum over `L` is attained and equals
`sInf {sSup ((fun x => f x y) '' L) | y ∈ K}`. -/
theorem sion_minimax_real {L : Set E} {K : Set F} {f : E → F → ℝ}
    (hne_L : L.Nonempty) (hc_L : Convex ℝ L) (hk_L : IsCompact L)
    (hne_K : K.Nonempty) (hc_K : Convex ℝ K)
    (hL_usc : ∀ y ∈ K, UpperSemicontinuousOn (fun x => f x y) L)
    (hL_qc : ∀ y ∈ K, QuasiconcaveOn ℝ L (fun x => f x y))
    (hK_lsc : ∀ x ∈ L, LowerSemicontinuousOn (fun y => f x y) K)
    (hK_qx : ∀ x ∈ L, QuasiconvexOn ℝ K (fun y => f x y))
    (hbdd : ∀ x ∈ L, BddBelow (f x '' K)) :
    (∃ x₀ ∈ L, ∀ x ∈ L, sInf (f x '' K) ≤ sInf (f x₀ '' K)) ∧
    sSup ((fun x => sInf (f x '' K)) '' L) =
      sInf ((fun y => sSup ((fun x => f x y) '' L)) '' K) := by
  have hmax_y : ∀ y ∈ K, ∃ x_y ∈ L, ∀ x ∈ L, f x y ≤ f x_y y := fun y hy =>
    (hL_usc y hy).exists_isMaxOn hne_L hk_L
  have hbdd_y : ∀ y ∈ K, BddAbove ((fun x => f x y) '' L) := fun y hy => by
    obtain ⟨x_y, _, hmax⟩ := hmax_y y hy
    exact ⟨f x_y y, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩
  have hinf_usc : UpperSemicontinuousOn (fun x => sInf (f x '' K)) L := by
    intro x hx b hb
    have hlt : ∃ y ∈ K, f x y < b := by
      by_contra hall
      push Not at hall
      have hge : b ≤ sInf (f x '' K) :=
        le_csInf (hne_K.image (f x)) (by rintro _ ⟨y, hy, rfl⟩; exact hall y hy)
      linarith
    obtain ⟨y, hy, hyb⟩ := hlt
    have hnear := hL_usc y hy x hx b hyb
    filter_upwards [hnear, self_mem_nhdsWithin] with z hz hzL
    exact lt_of_le_of_lt (csInf_le (hbdd z hzL) ⟨y, hy, rfl⟩) hz
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hinf_usc.exists_isMaxOn hne_L hk_L
  refine ⟨⟨x₀, hx₀, fun x hx => hx₀_max hx⟩, ?_⟩
  have hLHS : ((sSup ((fun x => sInf (f x '' K)) '' L) : ℝ) : EReal) =
      ⨆ x ∈ L, ⨅ y ∈ K, (f x y : EReal) := by
    have hsup_eq : sSup ((fun x => sInf (f x '' K)) '' L) = sInf (f x₀ '' K) := by
      apply le_antisymm
      · exact csSup_le (hne_L.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx)
      · exact le_csSup ⟨sInf (f x₀ '' K), by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx⟩
          ⟨x₀, hx₀, rfl⟩
    rw [hsup_eq]
    apply le_antisymm
    · refine le_iSup₂_of_le x₀ hx₀ ?_
      refine le_iInf₂ fun y hy => ?_
      exact_mod_cast csInf_le (hbdd x₀ hx₀) ⟨y, hy, rfl⟩
    · refine iSup₂_le fun x hx => ?_
      have hle : sInf (f x '' K) ≤ sInf (f x₀ '' K) := hx₀_max hx
      have hinf_le : (⨅ y ∈ K, (f x y : EReal)) ≤ ((sInf (f x '' K) : ℝ) : EReal) := by
        obtain ⟨m, hm⟩ := hbdd x hx
        have hbot : (⨅ y ∈ K, (f x y : EReal)) ≠ ⊥ := by
          intro h
          have hge : (m : EReal) ≤ ⨅ y ∈ K, (f x y : EReal) :=
            le_iInf₂ fun y hy => by exact_mod_cast hm ⟨y, hy, rfl⟩
          rw [h] at hge; exact not_le_of_gt (EReal.bot_lt_coe m) hge
        have ⟨y₀, hy₀⟩ := hne_K
        have htop : (⨅ y ∈ K, (f x y : EReal)) ≠ ⊤ := by
          intro h
          have hle' : (⨅ y ∈ K, (f x y : EReal)) ≤ (f x y₀ : EReal) := iInf₂_le y₀ hy₀
          rw [h] at hle'; exact not_le_of_gt (EReal.coe_lt_top _) hle'
        rw [← EReal.coe_toReal htop hbot]
        exact_mod_cast le_csInf (hne_K.image (f x)) (by
          rintro _ ⟨y, hy, rfl⟩
          have h' : ((⨅ y' ∈ K, (f x y' : EReal)).toReal : EReal) ≤ (f x y : EReal) :=
            (EReal.coe_toReal htop hbot).symm ▸ iInf₂_le y hy
          exact_mod_cast h')
      exact hinf_le.trans (by exact_mod_cast hle)
  have hRHS : ((sInf ((fun y => sSup ((fun x => f x y) '' L)) '' K) : ℝ) : EReal) =
      ⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal) := by
    have hsup_y : ∀ y ∈ K, ((sSup ((fun x => f x y) '' L) : ℝ) : EReal) =
        ⨆ x ∈ L, (f x y : EReal) := fun y hy => by
      obtain ⟨x_y, hx_y, hmax⟩ := hmax_y y hy
      have heq : sSup ((fun x => f x y) '' L) = f x_y y := by
        apply le_antisymm
        · exact csSup_le (hne_L.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx)
        · exact le_csSup (hbdd_y y hy) ⟨x_y, hx_y, rfl⟩
      rw [heq]
      apply le_antisymm
      · exact le_iSup₂_of_le x_y hx_y le_rfl
      · exact iSup₂_le fun x hx => by exact_mod_cast hmax x hx
    have hbdd_rhs : BddBelow ((fun y => sSup ((fun x => f x y) '' L)) '' K) := by
      refine ⟨sInf (f x₀ '' K), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (csInf_le (hbdd x₀ hx₀) ⟨y, hy, rfl⟩).trans (le_csSup (hbdd_y y hy) ⟨x₀, hx₀, rfl⟩)
    apply le_antisymm
    · refine le_iInf₂ fun y hy => ?_
      rw [← hsup_y y hy]
      exact_mod_cast csInf_le hbdd_rhs ⟨y, hy, rfl⟩
    · have hbot : (⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal)) ≠ ⊥ := by
        intro h
        have hge : ((sInf (f x₀ '' K) : ℝ) : EReal) ≤ ⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal) :=
          le_iInf₂ fun y hy => by
            rw [← hsup_y y hy]
            exact_mod_cast (csInf_le (hbdd x₀ hx₀) ⟨y, hy, rfl⟩).trans
              (le_csSup (hbdd_y y hy) ⟨x₀, hx₀, rfl⟩)
        rw [h] at hge; exact not_le_of_gt (EReal.bot_lt_coe _) hge
      have ⟨y₀, hy₀⟩ := hne_K
      have htop : (⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal)) ≠ ⊤ := by
        intro h
        have hle' : (⨅ y ∈ K, ⨆ x ∈ L, (f x y : EReal)) ≤
            ((sSup ((fun x => f x y₀) '' L) : ℝ) : EReal) := by
          rw [hsup_y y₀ hy₀]; exact iInf₂_le y₀ hy₀
        rw [h] at hle'; exact not_le_of_gt (EReal.coe_lt_top _) hle'
      rw [← EReal.coe_toReal htop hbot]
      exact_mod_cast le_csInf (hne_K.image (fun y => sSup ((fun x => f x y) '' L))) (by
        rintro _ ⟨y, hy, rfl⟩
        have h' : ((⨅ y' ∈ K, ⨆ x ∈ L, (f x y' : EReal)).toReal : EReal) ≤
            ((sSup ((fun x => f x y) '' L) : ℝ) : EReal) := by
          rw [EReal.coe_toReal htop hbot, hsup_y y hy]; exact iInf₂_le y hy
        exact_mod_cast h')
  have hmin := sion_minimax_ereal hne_L hc_L hk_L hc_K hL_usc hL_qc hK_lsc hK_qx
  rw [← hLHS, ← hRHS] at hmin
  exact_mod_cast hmin

end SionWrapper

end Papers.arxiv_2610_06835
