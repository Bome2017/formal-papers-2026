module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_27609.Protocol

/-!
# Coalition Evaluation, Preprocessing Privacy, Canonical Lift, and Coupling

Formalization of the algebraic and distributional foundations of Section V.A of Kim, Pham,
Kruglik, and Kiah, *"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation"*
(`arXiv:2610.27609v1`, `itw_bsss.tex`, lines 342–370):
1. Coalition evaluation map $E_T : B[X] \to (T \to B)$, matched-pair submodule and uniformity
   (`matchedPolySubmodule`, `matchedPolyEquiv`, `freshMatchedPair_conditional_uniform_pmf`),
   joint evaluation kernel $\mathcal{K}_T$ and bounded kernel $\mathcal{K}_{T, d}$
   (`jointEvalKernel`, `boundedJointEvalKernel`), Vandermonde kernel equivalences
   (`vandermondeKernelEquiv`, `vandermondeBoundedKernelEquiv`, `vandermondeCosetEquiv`), and
   batch conditional-uniformity preservation (`preprocBatch_preserves_conditional_uniformity`).
2. Canonical linear lift $L_T : \mathbb{F} \to B[X]_{\le d}$ (Eq. 10, ):
   `canonicalLiftNoise`, `canonicalLift`, `canonicalLiftLinearMap`, `canonicalLiftNoise_unique`,
   `decodePoly_canonicalLift`, `evalOnCoalition_canonicalLift`.
3. Online wire invariant (Eq. 11, ) and matched-pair coupling
   (Eq. 12, ): `WireInvariant`, `coupledAtomicPoly`, `coupledCompactPoly`,
   `matchedPairCouplingEquiv`, `matchedSharingPairCouplingEquiv`, and bounded-kernel membership
   (`couplingShiftPolyPair_mem_boundedKernel`).
-/

namespace Papers.arxiv_2610_27609

open Polynomial Finset
open scoped Matrix

public section

/-! ### 1. Section V.A — Coalition Evaluation Map $E_T$ & Preprocessing Privacy -/

section CoalitionEvalCommRing
variable {B : Type*} [CommRing B]

/-- The coalition evaluation map $E_T : B[X] \to (T \to B)$ evaluating $p \in B[X]$ at
$\{\alpha_i : i \in T\}$ (Section V.A, line 346). -/
def evalOnCoalition {n : ℕ} (α : Fin n → B) (T : Finset (Fin n)) (p : Polynomial B)
    (i : T) : B :=
  p.eval (α i.1)

lemma evalOnCoalition_def {n : ℕ} (α : Fin n → B) (T : Finset (Fin n)) (p : Polynomial B) :
    evalOnCoalition α T p = fun i : T ↦ p.eval (α i.1) := by rfl

@[simp, grind =] lemma evalOnCoalition_apply {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (p : Polynomial B) (i : T) :
    evalOnCoalition α T p i = p.eval (α i.1) := by rfl

@[grind =] lemma evalOnCoalition_zero {n : ℕ} (α : Fin n → B) (T : Finset (Fin n)) :
    evalOnCoalition α T (0 : Polynomial B) = 0 := by ext i; simp [evalOnCoalition]

@[grind =] lemma evalOnCoalition_add {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (p q : Polynomial B) :
    evalOnCoalition α T (p + q) = evalOnCoalition α T p + evalOnCoalition α T q := by
  ext i; simp [evalOnCoalition]

@[grind =] lemma evalOnCoalition_neg {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (p : Polynomial B) :
    evalOnCoalition α T (-p) = -evalOnCoalition α T p := by
  ext i; simp [evalOnCoalition]

@[grind =] lemma evalOnCoalition_sub {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (p q : Polynomial B) :
    evalOnCoalition α T (p - q) = evalOnCoalition α T p - evalOnCoalition α T q := by
  ext i; simp [evalOnCoalition]

@[grind =] lemma evalOnCoalition_smul {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (c : B) (p : Polynomial B) :
    evalOnCoalition α T (c • p) = c • evalOnCoalition α T p := by
  ext i; simp [evalOnCoalition]

@[grind =] lemma evalOnCoalition_mul {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (p q : Polynomial B) :
    evalOnCoalition α T (p * q) = evalOnCoalition α T p * evalOnCoalition α T q := by
  ext i; simp [evalOnCoalition]

/-- The $B$-linear coalition evaluation map $E_T : B[X] \toₗ[B] (T \to B)$ (Section V.A). -/
def evalOnCoalitionLinearMap {n : ℕ} (α : Fin n → B) (T : Finset (Fin n)) :
    Polynomial B →ₗ[B] (T → B) where
  toFun := evalOnCoalition α T
  map_add' := evalOnCoalition_add α T
  map_smul' := evalOnCoalition_smul α T

@[simp, grind =] lemma evalOnCoalitionLinearMap_apply {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    (p : Polynomial B) : evalOnCoalitionLinearMap α T p = evalOnCoalition α T p := by rfl

lemma evalOnCoalition_atomicPoly {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) (a : AdjoinRoot F) (z : Polynomial B) :
    evalOnCoalition α T (atomicPoly F e a z) = fun i : T ↦ atomicShare F e α a z i.1 := by
  ext i; simp [evalOnCoalition, atomicShare_apply]

lemma evalOnCoalition_compactPoly {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) (a : AdjoinRoot F) (ρ Z : Polynomial B) :
    evalOnCoalition α T (compactPoly F e a ρ Z) = fun i : T ↦ compactShare F e α a ρ Z i.1 := by
  ext i; simp [evalOnCoalition, compactShare_apply]

end CoalitionEvalCommRing

section PreprocessingPrivacy
variable {B : Type*} [Field B]

/-- For fixed $g_r \in B[X]_{\le 2d}$ and $|T| \le t$, independent $z_r \in B[X]_{< t}$ makes
$E_T f_r$ uniform over $B^T$ (Section V.A, line 350). -/
theorem freshMatchedPair_evalOnCoalition_uniform [Fintype B] {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (g_r : Polynomial B)
    {T : Finset (Fin n)} (hT : T.card ≤ t) (y_f : T → B) :
    uniformFibreCard
      (fun z_r : Polynomial.degreeLT B t ↦
        evalOnCoalition α T (atomicPoly F e (decodePoly F e g_r) z_r.1)) y_f =
      Fintype.card B ^ (t - T.card) := by
  have hfun :
      (fun z_r : Polynomial.degreeLT B t ↦
          evalOnCoalition α T (atomicPoly F e (decodePoly F e g_r) z_r.1)) =
        (fun z_r : Polynomial.degreeLT B t ↦
          fun i : T ↦ atomicShare F e α (decodePoly F e g_r) z_r.1 i.1) := by
    funext z_r; exact evalOnCoalition_atomicPoly F e α T (decodePoly F e g_r) z_r.1
  rw [hfun]
  exact atomicSharing_private F e hα_inj hα_ne (decodePoly F e g_r) hT y_f

/-- The $B$-submodule of valid matched polynomial pairs $(\hat{f}, \hat{g}) \in B[X]_{\le d} \times
B[X]_{\le 2d}$ with $\mathrm{Dec}(\hat{f}) = \mathrm{Dec}(\hat{g})$ (Section V.A, line 350). -/
noncomputable def matchedPolySubmodule (F : Polynomial B) (e d : ℕ) :
    Submodule B (Polynomial B × Polynomial B) where
  carrier := {fg | fg.1 ∈ Polynomial.degreeLT B (d + 1) ∧
    fg.1 %ₘ Polynomial.X ^ (2 * e - 1) = polyRep F (decodePoly F e fg.1) ∧
    fg.2 ∈ Polynomial.degreeLT B (2 * d + 1) ∧ decodePoly F e fg.1 = decodePoly F e fg.2}
  add_mem' {a b} ha hb := ⟨Submodule.add_mem _ ha.1 hb.1,
    by rw [Prod.fst_add, Polynomial.add_modByMonic, decodePoly_add, polyRep_add, ha.2.1, hb.2.1],
    Submodule.add_mem _ ha.2.2.1 hb.2.2.1,
    by rw [Prod.fst_add, Prod.snd_add, decodePoly_add, decodePoly_add, ha.2.2.2, hb.2.2.2]⟩
  zero_mem' := ⟨Submodule.zero_mem _, by simp, Submodule.zero_mem _, by simp⟩
  smul_mem' c {a} ha := ⟨Submodule.smul_mem _ c ha.1,
    by rw [Prod.smul_fst, Polynomial.smul_modByMonic, decodePoly_smul, polyRep_smul, ha.2.1],
    Submodule.smul_mem _ c ha.2.2.1,
    by rw [Prod.smul_fst, Prod.smul_snd, decodePoly_smul, decodePoly_smul, ha.2.2.2]⟩

@[simp, grind =] lemma mem_matchedPolySubmodule_iff (F : Polynomial B) (e d : ℕ)
    (fg : Polynomial B × Polynomial B) :
    fg ∈ matchedPolySubmodule F e d ↔
      fg.1 ∈ Polynomial.degreeLT B (d + 1) ∧
      fg.1 %ₘ Polynomial.X ^ (2 * e - 1) = polyRep F (decodePoly F e fg.1) ∧
      fg.2 ∈ Polynomial.degreeLT B (2 * d + 1) ∧
      decodePoly F e fg.1 = decodePoly F e fg.2 := by rfl

theorem atomicCompactPair_mem_matchedPolySubmodule {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (r : AdjoinRoot F) {z_r ρ_r Z_r : Polynomial B}
    (hz : z_r ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (hρ : ρ_r ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z_r ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    (atomicPoly F e r z_r, compactPoly F e r ρ_r Z_r) ∈ matchedPolySubmodule F e d := by
  refine ⟨atomicPoly_mem_degreeLT hF hF_deg hd r hz, ?_,
    compactPoly_mem_degreeLT hF hF_deg he (by omega) r hρ hZ, ?_⟩
  · rw [decodePoly_atomicPoly hF hF_deg he r z_r, ← extractLowCoeffs_def]
    exact extractLowCoeffs_two_mul_sub_one_atomicPoly hF hF_deg he r z_r
  · rw [decodePoly_atomicPoly hF hF_deg he r z_r, decodePoly_compactPoly hF hF_deg he r hρ Z_r]

/-- The $B$-linear isomorphism `ValidMatchedPairTape F e d ≃ₗ[B] matchedPolySubmodule F e d`
sending $(r, z_r, \rho_r, Z_r)$ to $(f_r, g_r)$ (Section V.A, line 350). -/
noncomputable def matchedPolyEquiv {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d) :
    ValidMatchedPairTape F e d ≃ₗ[B] matchedPolySubmodule F e d where
  toFun p := ⟨(atomicPoly F e p.1 p.2.1.1, compactPoly F e p.1 p.2.2.1.1 p.2.2.2.1),
    atomicCompactPair_mem_matchedPolySubmodule hF hF_deg he hd p.1 p.2.1.2 p.2.2.1.2 p.2.2.2.2⟩
  map_add' p₁ p₂ := Subtype.ext <| Prod.ext (atomicPoly_add F e p₁.1 p₂.1 p₁.2.1.1 p₂.2.1.1)
    (compactPoly_add F e p₁.1 p₂.1 p₁.2.2.1.1 p₂.2.2.1.1 p₁.2.2.2.1 p₂.2.2.2.1)
  map_smul' c p := Subtype.ext <| Prod.ext (atomicPoly_smul F e c p.1 p.2.1.1)
    (compactPoly_smul F e c p.1 p.2.2.1.1 p.2.2.2.1)
  invFun fg :=
    let cInv := (compactPolyEquiv hF hF_deg he (by omega : 2 * e - 1 ≤ 2 * d)).symm
      ⟨fg.1.2, fg.2.2.2.1⟩
    (decodePoly F e fg.1.1,
     ⟨fg.1.1 /ₘ Polynomial.X ^ (2 * e - 1),
      divByMonic_mem_degreeLT (Polynomial.monic_X_pow (2 * e - 1))
        (Polynomial.natDegree_X_pow (2 * e - 1)) (by
          have hcast : (((2 * e - 1) + (d - (2 * e - 1) + 1) : ℕ) : WithBot ℕ) = (d + 1 : ℕ) := by
            exact_mod_cast (by omega : (2 * e - 1) + (d - (2 * e - 1) + 1) = d + 1)
          rw [hcast]; exact Polynomial.mem_degreeLT.mp fg.2.1)⟩,
     cInv.2.1, cInv.2.2)
  left_inv p := by
    rcases p with ⟨r, z_r, ρ_r, Z_r⟩
    have hdiv_f : atomicPoly F e r z_r.1 /ₘ Polynomial.X ^ (2 * e - 1) = z_r.1 := by
      refine (Polynomial.div_modByMonic_unique z_r.1 (polyRep F r)
        (Polynomial.monic_X_pow (2 * e - 1)) ⟨by rw [atomicPoly_def], ?_⟩).1
      rw [Polynomial.degree_X_pow]
      exact (degree_polyRep_lt hF hF_deg r).trans_le (by exact_mod_cast (by omega : e ≤ 2 * e - 1))
    let eC := compactPolyEquiv hF hF_deg he (by omega : 2 * e - 1 ≤ 2 * d)
    have hsub :
        (⟨compactPoly F e r ρ_r.1 Z_r.1,
          compactPoly_mem_degreeLT hF hF_deg he (by omega) r ρ_r.2 Z_r.2⟩ :
          Polynomial.degreeLT B (2 * d + 1)) = eC (r, ρ_r, Z_r) :=
      Subtype.ext (compactPolyEquiv_apply hF hF_deg he (by omega) (r, ρ_r, Z_r)).symm
    have hc : eC.symm ⟨compactPoly F e r ρ_r.1 Z_r.1,
        compactPoly_mem_degreeLT hF hF_deg he (by omega) r ρ_r.2 Z_r.2⟩ = (r, ρ_r, Z_r) := by
      rw [hsub, eC.symm_apply_apply]
    exact Prod.ext (decodePoly_atomicPoly hF hF_deg he r z_r.1)
      (Prod.ext (Subtype.ext hdiv_f) (Prod.ext (congrArg (fun q ↦ q.2.1) hc)
        (congrArg (fun q ↦ q.2.2) hc)))
  right_inv fg := by
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · change atomicPoly F e (decodePoly F e fg.1.1) (fg.1.1 /ₘ Polynomial.X ^ (2 * e - 1)) = fg.1.1
      rw [atomicPoly_def, ← fg.2.2.1,
        Polynomial.modByMonic_add_div fg.1.1 (Polynomial.X ^ (2 * e - 1))]
    · let eC := compactPolyEquiv hF hF_deg he (by omega : 2 * e - 1 ≤ 2 * d)
      set gSub : Polynomial.degreeLT B (2 * d + 1) := ⟨fg.1.2, fg.2.2.2.1⟩
      change compactPoly F e (decodePoly F e fg.1.1)
        (eC.symm gSub).2.1.1 (eC.symm gSub).2.2.1 = fg.1.2
      have hce : (eC (eC.symm gSub)).1 = fg.1.2 :=
        congrArg Subtype.val (eC.apply_symm_apply gSub)
      rw [compactPolyEquiv_apply] at hce
      have hdec : (eC.symm gSub).1 = decodePoly F e fg.1.1 := by
        have hdec' := congrArg (decodePoly F e) hce
        rw [decodePoly_compactPoly hF hF_deg he _ (eC.symm gSub).2.1.2] at hdec'
        exact hdec'.trans fg.2.2.2.2.symm
      rw [← hdec]; exact hce

@[simp] lemma matchedPolyEquiv_val {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (p : ValidMatchedPairTape F e d) :
    (matchedPolyEquiv hF hF_deg he hd p : Polynomial B × Polynomial B) =
      (atomicPoly F e p.1 p.2.1.1, compactPoly F e p.1 p.2.2.1.1 p.2.2.2.1) := by rfl

/-- Uniformity of fresh matched pairs over `matchedPolySubmodule F e d` (Section V.A, line 350). -/
theorem freshMatchedPair_conditional_uniform [Fintype B] {F : Polynomial B} {e d : ℕ}
    [Fintype (AdjoinRoot F)] (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e)
    (hd : 2 * e - 1 ≤ d) (fg : matchedPolySubmodule F e d) :
    uniformFibreCard (matchedPolyEquiv hF hF_deg he hd) fg = 1 :=
  uniformFibreCard_equiv (matchedPolyEquiv hF hF_deg he hd).toEquiv fg

/-- `PMF` form of fresh matched-pair uniformity over `matchedPolySubmodule F e d`. -/
theorem freshMatchedPair_conditional_uniform_pmf [Fintype B] {F : Polynomial B} {e d : ℕ}
    [Fintype (AdjoinRoot F)] [Fintype (matchedPolySubmodule F e d)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d) :
    (uniformPMF _).map (matchedPolyEquiv hF hF_deg he hd) =
      uniformPMF (matchedPolySubmodule F e d) :=
  uniformPMF_map_equiv (matchedPolyEquiv hF hF_deg he hd).toEquiv

/-- The joint evaluation kernel $\mathcal{K}_T = \{(\hat{f}, \hat{g}) : \mathrm{Dec}(\hat{f}) =
\mathrm{Dec}(\hat{g}),\, E_T \hat{f} = 0,\, E_T \hat{g} = 0\}$ (Section V.A, line 352). -/
noncomputable def jointEvalKernel {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) : Submodule B (Polynomial B × Polynomial B) where
  carrier := {fg | decodePoly F e fg.1 = decodePoly F e fg.2 ∧
    evalOnCoalition α T fg.1 = 0 ∧ evalOnCoalition α T fg.2 = 0}
  add_mem' {a b} ha hb :=
    ⟨by rw [Prod.fst_add, Prod.snd_add, decodePoly_add, decodePoly_add, ha.1, hb.1],
     by rw [Prod.fst_add, evalOnCoalition_add, ha.2.1, hb.2.1, add_zero],
     by rw [Prod.snd_add, evalOnCoalition_add, ha.2.2, hb.2.2, add_zero]⟩
  zero_mem' := ⟨by simp, evalOnCoalition_zero α T, evalOnCoalition_zero α T⟩
  smul_mem' c {a} ha :=
    ⟨by rw [Prod.smul_fst, Prod.smul_snd, decodePoly_smul, decodePoly_smul, ha.1],
     by rw [Prod.smul_fst, evalOnCoalition_smul, ha.2.1, smul_zero],
     by rw [Prod.smul_snd, evalOnCoalition_smul, ha.2.2, smul_zero]⟩

@[simp, grind =] lemma mem_jointEvalKernel_iff {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) (fg : Polynomial B × Polynomial B) :
    fg ∈ jointEvalKernel F e α T ↔
      decodePoly F e fg.1 = decodePoly F e fg.2 ∧
      evalOnCoalition α T fg.1 = 0 ∧ evalOnCoalition α T fg.2 = 0 := by rfl

/-- The degree-bounded joint evaluation kernel $\mathcal{K}_{T, d} =
\mathrm{matchedPolySubmodule}\; F\; e\; d \cap \mathcal{K}_T$ (Section V.A, line 352). -/
noncomputable def boundedJointEvalKernel {n : ℕ} (F : Polynomial B) (e d : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) : Submodule B (Polynomial B × Polynomial B) :=
  matchedPolySubmodule F e d ⊓ jointEvalKernel F e α T

lemma mem_boundedJointEvalKernel_iff {n : ℕ} (F : Polynomial B) (e d : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) (fg : Polynomial B × Polynomial B) :
    fg ∈ boundedJointEvalKernel F e d α T ↔
      fg ∈ matchedPolySubmodule F e d ∧ fg ∈ jointEvalKernel F e α T := by rfl

/-- Action of an $m \times m$ matrix over $B$ on an $m$-tuple in any $B$-module $M$. -/
def matrixModuleAct {m : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    (A : Matrix (Fin m) (Fin m) B) (v : Fin m → M) (k : Fin m) : M :=
  ∑ l : Fin m, A k l • v l

lemma matrixModuleAct_add {m : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    (A : Matrix (Fin m) (Fin m) B) (v₁ v₂ : Fin m → M) :
    matrixModuleAct A (v₁ + v₂) = matrixModuleAct A v₁ + matrixModuleAct A v₂ := by
  ext k; simp [matrixModuleAct, smul_add, Finset.sum_add_distrib]

lemma matrixModuleAct_smul {m : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    (A : Matrix (Fin m) (Fin m) B) (c : B) (v : Fin m → M) :
    matrixModuleAct A (c • v) = c • matrixModuleAct A v := by
  ext k; simp only [matrixModuleAct, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ smul_comm (A k l) c (v l)

lemma matrixModuleAct_comp {m : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    (A₁ A₂ : Matrix (Fin m) (Fin m) B) (v : Fin m → M) :
    matrixModuleAct A₁ (matrixModuleAct A₂ v) = matrixModuleAct (A₁ * A₂) v := by
  ext k; simp only [matrixModuleAct, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

@[simp] lemma matrixModuleAct_one {m : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    (v : Fin m → M) :
    matrixModuleAct (1 : Matrix (Fin m) (Fin m) B) v = v := by
  ext k; simp [matrixModuleAct, Matrix.one_apply]

/-- For any $B$-module $M$ and any $m$ honest dealers $\iota : \mathrm{Fin}\; m \hookrightarrow
\mathrm{Fin}\; n$, the invertible Vandermonde submatrix `preprocSubmatrix α ι` induces a
$B$-linear equivalence `(Fin m → M) ≃ₗ[B] (Fin m → M)`. -/
noncomputable def preprocSubmatrixModuleEquiv {n m : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    {α : Fin n → B} (hα : Function.Injective α) {ι : Fin m → Fin n} (hι : Function.Injective ι) :
    (Fin m → M) ≃ₗ[B] (Fin m → M) where
  toFun := matrixModuleAct (preprocSubmatrix α ι)
  map_add' := matrixModuleAct_add (preprocSubmatrix α ι)
  map_smul' := matrixModuleAct_smul (preprocSubmatrix α ι)
  invFun := matrixModuleAct (preprocSubmatrix α ι)⁻¹
  left_inv v := by
    rw [matrixModuleAct_comp,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_preprocSubmatrix_ne_zero hα hι)),
      matrixModuleAct_one]
  right_inv w := by
    rw [matrixModuleAct_comp,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_preprocSubmatrix_ne_zero hα hι)),
      matrixModuleAct_one]

/-- Vandermonde submatrix equivalence on $\mathcal{K}_T^m$ (Section V.A, line 352). -/
noncomputable def vandermondeKernelEquiv {n m : ℕ} (F : Polynomial B) (e : ℕ) {α : Fin n → B}
    (hα : Function.Injective α) (T : Finset (Fin n)) {ι : Fin m → Fin n}
    (hι : Function.Injective ι) :
    (Fin m → jointEvalKernel F e α T) ≃ₗ[B] (Fin m → jointEvalKernel F e α T) :=
  preprocSubmatrixModuleEquiv hα hι

@[simp, grind =] lemma vandermondeKernelEquiv_apply {n m : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα : Function.Injective α) (T : Finset (Fin n)) {ι : Fin m → Fin n}
    (hι : Function.Injective ι) (v : Fin m → jointEvalKernel F e α T) (k : Fin m) :
    vandermondeKernelEquiv F e hα T hι v k = ∑ l : Fin m, preprocSubmatrix α ι k l • v l := by
  rfl

/-- Vandermonde submatrix equivalence on the degree-bounded kernel $\mathcal{K}_{T, d}^m$
(Section V.A, line 352). -/
noncomputable def vandermondeBoundedKernelEquiv {n m : ℕ} (F : Polynomial B) (e d : ℕ)
    {α : Fin n → B} (hα : Function.Injective α) (T : Finset (Fin n)) {ι : Fin m → Fin n}
    (hι : Function.Injective ι) :
    (Fin m → boundedJointEvalKernel F e d α T) ≃ₗ[B]
      (Fin m → boundedJointEvalKernel F e d α T) :=
  preprocSubmatrixModuleEquiv hα hι

@[simp, grind =] lemma vandermondeBoundedKernelEquiv_apply {n m : ℕ} (F : Polynomial B)
    (e d : ℕ) {α : Fin n → B} (hα : Function.Injective α) (T : Finset (Fin n))
    {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (v : Fin m → boundedJointEvalKernel F e d α T) (k : Fin m) :
    vandermondeBoundedKernelEquiv F e d hα T hι v k =
      ∑ l : Fin m, preprocSubmatrix α ι k l • v l := by rfl

/-- Affine coset $p_0 + \mathcal{K}_{T, d}^m$ of dealer or extracted matched-pair polynomial
vectors sharing fixed coalition evaluations (Section V.A, line 352). -/
abbrev PreprocCoset {n m : ℕ} (F : Polynomial B) (e d : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) (p₀ : Fin m → Polynomial B × Polynomial B) : Type _ :=
  {p : Fin m → Polynomial B × Polynomial B //
    ∀ l, p l - p₀ l ∈ boundedJointEvalKernel F e d α T}

scoped instance instNonemptyPreprocCoset {n m : ℕ} (F : Polynomial B) (e d : ℕ) (α : Fin n → B)
    (T : Finset (Fin n)) (p₀ : Fin m → Polynomial B × Polynomial B) :
    Nonempty (PreprocCoset F e d α T p₀) :=
  ⟨⟨p₀, fun _ ↦ by rw [sub_self]; exact Submodule.zero_mem _⟩⟩

/-- On any product of affine cosets $p_0 + \mathcal{K}_{T, d}^m$ of the bounded joint evaluation
kernel (with fixed contribution $q_0$ from the remaining dealers), Vandermonde extraction induces a
bijection onto $(q_0 + M_\iota p_0) + \mathcal{K}_{T, d}^m$ (Section V.A, line 352). -/
noncomputable def vandermondeCosetEquiv {n m : ℕ} (F : Polynomial B) (e d : ℕ) {α : Fin n → B}
    (hα : Function.Injective α) (T : Finset (Fin n)) {ι : Fin m → Fin n}
    (hι : Function.Injective ι) (p₀ q₀ : Fin m → Polynomial B × Polynomial B) :
    PreprocCoset F e d α T p₀ ≃
      PreprocCoset F e d α T (fun k ↦ q₀ k + matrixModuleAct (preprocSubmatrix α ι) p₀ k) :=
  ({ toFun := fun p ↦ fun l ↦ ⟨p.1 l - p₀ l, p.2 l⟩
     invFun := fun δ ↦ ⟨fun l ↦ p₀ l + (δ l).1, fun l ↦ by rw [add_sub_cancel_left]; exact (δ l).2⟩
     left_inv := fun p ↦ Subtype.ext (funext fun l ↦ add_sub_cancel (p₀ l) (p.1 l))
     right_inv := fun δ ↦ funext fun l ↦ Subtype.ext (add_sub_cancel_left (p₀ l) (δ l).1) } :
    PreprocCoset F e d α T p₀ ≃ (Fin m → boundedJointEvalKernel F e d α T)).trans
  ((vandermondeBoundedKernelEquiv F e d hα T hι).toEquiv.trans
    { toFun := fun δ ↦
        ⟨fun k ↦ q₀ k + matrixModuleAct (preprocSubmatrix α ι) p₀ k + (δ k).1,
         fun k ↦ by rw [add_sub_cancel_left]; exact (δ k).2⟩
      invFun := fun q ↦ fun k ↦
        ⟨q.1 k - (q₀ k + matrixModuleAct (preprocSubmatrix α ι) p₀ k), q.2 k⟩
      left_inv := fun δ ↦ funext fun k ↦ Subtype.ext (add_sub_cancel_left _ (δ k).1)
      right_inv := fun q ↦ Subtype.ext (funext fun k ↦ add_sub_cancel _ (q.1 k)) })

/-- Distributional `PMF` preservation in Section V.A (line 352): conditioned on fixed corrupted
dealer contributions $q_0$ and fixed coalition evaluations of $m$ honest dealers (parameterized by
the affine coset $p_0 + \mathcal{K}_{T, d}^m$), uniform honest dealer randomness induces the
uniform `PMF` on the output coset $(q_0 + M_\iota p_0) + \mathcal{K}_{T, d}^m$. -/
theorem preprocBatch_preserves_conditional_uniformity {n m : ℕ} (F : Polynomial B)
    (e d : ℕ) {α : Fin n → B} (hα : Function.Injective α) (T : Finset (Fin n))
    {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (p₀ q₀ : Fin m → Polynomial B × Polynomial B)
    [Fintype (PreprocCoset F e d α T p₀)]
    [Fintype (PreprocCoset F e d α T
      (fun k ↦ q₀ k + matrixModuleAct (preprocSubmatrix α ι) p₀ k))] :
    (uniformPMF _).map (vandermondeCosetEquiv F e d hα T hι p₀ q₀) = uniformPMF _ :=
  uniformPMF_map_equiv (vandermondeCosetEquiv F e d hα T hι p₀ q₀)

end PreprocessingPrivacy

/-! ### 2. Section V.A — Canonical Linear Lift $L_T : \mathbb{F} \to B[X]_{\le d}$ (Eq. 10) -/

section CanonicalLift
variable {B : Type*} [Field B]

/-- The unique degree-$< |T|$ noise polynomial $z_T(\Delta) \in B[X]_{< |T|}$ solving
$(\tilde{\Delta} + X^{2e-1} z_T(\Delta))(\alpha_i) = 0$ for all $i \in T$ (Eq. 10). -/
noncomputable def canonicalLiftNoiseSub {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    Polynomial.degreeLT B T.card :=
  -(coalitionNoiseEvalEquiv e T hα_inj hα_ne).symm (evalOnCoalition α T (polyRep F Δ))

/-- The unique noise polynomial $z_T(\Delta)(X) \in B[X]$ of degree $< |T|$ (Eq. 10). -/
noncomputable def canonicalLiftNoise {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    Polynomial B :=
  (canonicalLiftNoiseSub F e T hα_inj hα_ne Δ).1

lemma canonicalLiftNoise_def {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne Δ =
      (-(coalitionNoiseEvalEquiv e T hα_inj hα_ne).symm (evalOnCoalition α T (polyRep F Δ))).1 := by
  rfl

/-- The explicit $B$-linear canonical lift $L_T : \mathbb{F} \to B[X]_{\le d}$
(Eq. 10, ). -/
noncomputable def canonicalLift {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    Polynomial B :=
  atomicPoly F e Δ (canonicalLiftNoise F e T hα_inj hα_ne Δ)

lemma canonicalLift_def {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne Δ =
      atomicPoly F e Δ (canonicalLiftNoise F e T hα_inj hα_ne Δ) := by rfl

lemma canonicalLift_eq_polyRep_add {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne Δ =
      polyRep F Δ + Polynomial.X ^ (2 * e - 1) * canonicalLiftNoise F e T hα_inj hα_ne Δ := by
  rw [canonicalLift_def, atomicPoly_def]

theorem canonicalLiftNoise_mem_degreeLT_card {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne Δ ∈ Polynomial.degreeLT B T.card :=
  (canonicalLiftNoiseSub F e T hα_inj hα_ne Δ).2

theorem canonicalLiftNoise_mem_degreeLT {n : ℕ} (F : Polynomial B) {e d : ℕ} {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) {α : Fin n → B} (hα_inj : Function.Injective α)
    (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne Δ ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1) :=
  Polynomial.degreeLT_mono hT (canonicalLiftNoise_mem_degreeLT_card F e T hα_inj hα_ne Δ)

theorem canonicalLift_eq_sum {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne Δ =
      polyRep F Δ + Polynomial.X ^ (2 * e - 1) * ∑ j ∈ Finset.range T.card,
        Polynomial.C ((canonicalLiftNoise F e T hα_inj hα_ne Δ).coeff j) * Polynomial.X ^ j := by
  rw [canonicalLift_eq_polyRep_add, ← extractLowCoeffs_eq_sum]; congr 2
  exact (extractLowCoeffs_of_degree_lt (Polynomial.mem_degreeLT.mp
    (canonicalLiftNoise_mem_degreeLT_card F e T hα_inj hα_ne Δ))).symm

@[simp] theorem canonicalLift_when_card_zero {n : ℕ} (F : Polynomial B) (e : ℕ)
    {T : Finset (Fin n)} (hT : T = ∅) {α : Fin n → B} (hα_inj : Function.Injective α)
    (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne Δ = polyRep F Δ := by
  subst hT; rw [canonicalLift_eq_sum, Finset.card_empty, Finset.range_zero, Finset.sum_empty,
    mul_zero, add_zero]

@[simp, grind =] lemma canonicalLiftNoise_zero {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) :
    canonicalLiftNoise F e T hα_inj hα_ne 0 = 0 := by
  simp [canonicalLiftNoise, canonicalLiftNoiseSub, evalOnCoalition_zero]

@[simp, grind =] lemma canonicalLiftNoise_add {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ₁ Δ₂ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne (Δ₁ + Δ₂) =
      canonicalLiftNoise F e T hα_inj hα_ne Δ₁ + canonicalLiftNoise F e T hα_inj hα_ne Δ₂ := by
  simp only [canonicalLiftNoise, canonicalLiftNoiseSub, polyRep_add, evalOnCoalition_add, map_add,
    neg_add_rev, Submodule.coe_add]; abel_nf

@[simp, grind =] lemma canonicalLiftNoise_neg {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne (-Δ) = -canonicalLiftNoise F e T hα_inj hα_ne Δ := by
  simp [canonicalLiftNoise, canonicalLiftNoiseSub, evalOnCoalition_neg]

@[simp, grind =] lemma canonicalLiftNoise_sub {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ₁ Δ₂ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne (Δ₁ - Δ₂) =
      canonicalLiftNoise F e T hα_inj hα_ne Δ₁ - canonicalLiftNoise F e T hα_inj hα_ne Δ₂ := by
  rw [sub_eq_add_neg, canonicalLiftNoise_add, canonicalLiftNoise_neg, sub_eq_add_neg]

@[simp, grind =] lemma canonicalLiftNoise_smul {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (c : B) (Δ : AdjoinRoot F) :
    canonicalLiftNoise F e T hα_inj hα_ne (c • Δ) =
      c • canonicalLiftNoise F e T hα_inj hα_ne Δ := by
  simp [canonicalLiftNoise, canonicalLiftNoiseSub, evalOnCoalition_smul]

@[simp, grind =] lemma canonicalLift_zero {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) :
    canonicalLift F e T hα_inj hα_ne 0 = 0 := by simp [canonicalLift]

@[simp, grind =] lemma canonicalLift_add {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ₁ Δ₂ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne (Δ₁ + Δ₂) =
      canonicalLift F e T hα_inj hα_ne Δ₁ + canonicalLift F e T hα_inj hα_ne Δ₂ := by
  rw [canonicalLift, canonicalLiftNoise_add, atomicPoly_add]; rfl

@[simp, grind =] lemma canonicalLift_neg {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne (-Δ) = -canonicalLift F e T hα_inj hα_ne Δ := by
  rw [canonicalLift, canonicalLiftNoise_neg, atomicPoly_neg]; rfl

@[simp, grind =] lemma canonicalLift_sub {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ₁ Δ₂ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne (Δ₁ - Δ₂) =
      canonicalLift F e T hα_inj hα_ne Δ₁ - canonicalLift F e T hα_inj hα_ne Δ₂ := by
  rw [canonicalLift, canonicalLiftNoise_sub, atomicPoly_sub]; rfl

@[simp, grind =] lemma canonicalLift_smul {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (c : B)
    (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne (c • Δ) = c • canonicalLift F e T hα_inj hα_ne Δ := by
  rw [canonicalLift, canonicalLiftNoise_smul, atomicPoly_smul]; rfl

/-- The canonical $\mathbb{B}$-linear lift $L_T : \mathbb{F} \to \mathbb{B}[X]$ (Eq. 10)
packaged as a `LinearMap`. -/
noncomputable def canonicalLiftLinearMap {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) :
    AdjoinRoot F →ₗ[B] Polynomial B where
  toFun := canonicalLift F e T hα_inj hα_ne
  map_add' := canonicalLift_add F e T hα_inj hα_ne
  map_smul' := canonicalLift_smul F e T hα_inj hα_ne

@[simp, grind =] lemma canonicalLiftLinearMap_apply {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ : AdjoinRoot F) :
    canonicalLiftLinearMap F e T hα_inj hα_ne Δ = canonicalLift F e T hα_inj hα_ne Δ := by rfl

theorem canonicalLift_mem_degreeLT {n : ℕ} {F : Polynomial B} {e d : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (hd : 2 * e - 1 ≤ d) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) {α : Fin n → B} (hα_inj : Function.Injective α)
    (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    canonicalLift F e T hα_inj hα_ne Δ ∈ Polynomial.degreeLT B (d + 1) :=
  atomicPoly_mem_degreeLT hF hF_deg hd Δ (canonicalLiftNoise_mem_degreeLT F hT hα_inj hα_ne Δ)

@[simp, grind =] theorem decodePoly_canonicalLift {n : ℕ} {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    decodePoly F e (canonicalLift F e T hα_inj hα_ne Δ) = Δ :=
  decodePoly_atomicPoly hF hF_deg he Δ (canonicalLiftNoise F e T hα_inj hα_ne Δ)

@[simp, grind =] theorem evalOnCoalition_canonicalLift {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (Δ : AdjoinRoot F) :
    evalOnCoalition α T (canonicalLift F e T hα_inj hα_ne Δ) = 0 := by
  ext i
  rw [evalOnCoalition_apply, Pi.zero_apply, canonicalLift_eq_polyRep_add, Polynomial.eval_add,
    canonicalLiftNoise]
  have heval := (coalitionNoiseEvalEquiv_apply e T hα_inj hα_ne
    (canonicalLiftNoiseSub F e T hα_inj hα_ne Δ) i).symm
  rw [heval, canonicalLiftNoiseSub, map_neg, LinearEquiv.apply_symm_apply, Pi.neg_apply,
    evalOnCoalition_apply, add_neg_cancel]

@[simp] lemma eval_canonicalLift_of_mem {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F)
    {i : Fin n} (hi : i ∈ T) :
    (canonicalLift F e T hα_inj hα_ne Δ).eval (α i) = 0 :=
  congr_fun (evalOnCoalition_canonicalLift F e T hα_inj hα_ne Δ) ⟨i, hi⟩

theorem canonicalLiftNoise_unique {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (Δ : AdjoinRoot F) :
    ∃! z : Polynomial.degreeLT B T.card, evalOnCoalition α T (atomicPoly F e Δ z.1) = 0 := by
  refine ⟨canonicalLiftNoiseSub F e T hα_inj hα_ne Δ,
    evalOnCoalition_canonicalLift F e T hα_inj hα_ne Δ, fun z hz ↦ ?_⟩
  apply (coalitionNoiseEvalEquiv e T hα_inj hα_ne).injective; ext i
  have hzi := congr_fun hz i
  rw [evalOnCoalition_apply, atomicPoly_def, Polynomial.eval_add] at hzi
  rw [coalitionNoiseEvalEquiv_apply, canonicalLiftNoiseSub, map_neg,
    LinearEquiv.apply_symm_apply, Pi.neg_apply, evalOnCoalition_apply]
  exact eq_neg_of_add_eq_zero_right hzi

end CanonicalLift

/-! ### 3. Section V.A — Wire Invariant (Eq. 11) & Matched-Pair Coupling (Eq. 12) -/

section WireInvariantAndCoupling
variable {B : Type*} [Field B]

/-- The online wire invariant $f_a(X) - f_{a'}(X) = L_T(a - a')(X)$ (Section V.A, Eq. 11). -/
def WireInvariant {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (f_a f_a' : Polynomial B)
    (a a' : AdjoinRoot F) : Prop :=
  f_a - f_a' = canonicalLift F e T hα_inj hα_ne (a - a')

lemma wireInvariant_def {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (f_a f_a' : Polynomial B)
    (a a' : AdjoinRoot F) :
    WireInvariant F e T hα_inj hα_ne f_a f_a' a a' ↔
      f_a - f_a' = canonicalLift F e T hα_inj hα_ne (a - a') := by rfl

theorem wireInvariant_atomicPoly_iff {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (a a' : AdjoinRoot F)
    (z_a z_a' : Polynomial B) :
    WireInvariant F e T hα_inj hα_ne (atomicPoly F e a z_a) (atomicPoly F e a' z_a') a a' ↔
      z_a - z_a' = canonicalLiftNoise F e T hα_inj hα_ne (a - a') := by
  rw [WireInvariant, ← atomicPoly_sub, canonicalLift_def, atomicPoly_def, atomicPoly_def,
    add_right_inj]
  exact mul_right_inj' (Polynomial.monic_X_pow (2 * e - 1)).ne_zero

theorem evalOnCoalition_eq_of_wireInvariant {n : ℕ} {F : Polynomial B} {e : ℕ}
    {T : Finset (Fin n)} {α : Fin n → B} {hα_inj : Function.Injective α} {hα_ne : ∀ i, α i ≠ 0}
    {f_a f_a' : Polynomial B} {a a' : AdjoinRoot F}
    (h : WireInvariant F e T hα_inj hα_ne f_a f_a' a a') :
    evalOnCoalition α T f_a = evalOnCoalition α T f_a' := by
  rw [← sub_eq_zero, ← evalOnCoalition_sub, h, evalOnCoalition_canonicalLift]

theorem evalOnCoalition_unmaskedAffinePoly_eq {n : ℕ} {W : Type*} (F : Polynomial B)
    (α : Fin n → B) (T : Finset (Fin n)) (s : AdjoinRoot F) (S : Finset W)
    (s_coeff : W → AdjoinRoot F) {f f' : W → Polynomial B}
    (hf : ∀ j ∈ S, evalOnCoalition α T (f j) = evalOnCoalition α T (f' j)) :
    evalOnCoalition α T (unmaskedAffinePoly F s S s_coeff f) =
      evalOnCoalition α T (unmaskedAffinePoly F s S s_coeff f') := by
  ext i; simp only [evalOnCoalition_apply, eval_unmaskedAffinePoly]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hfi := congr_fun (hf j hj) i; simp only [evalOnCoalition_apply] at hfi; rw [hfi]

theorem evalOnCoalition_mul_eq {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    {f_A f_A' f_B f_B' : Polynomial B}
    (hA : evalOnCoalition α T f_A = evalOnCoalition α T f_A')
    (hB : evalOnCoalition α T f_B = evalOnCoalition α T f_B') :
    evalOnCoalition α T (f_A * f_B) = evalOnCoalition α T (f_A' * f_B') := by
  rw [evalOnCoalition_mul, evalOnCoalition_mul, hA, hB]

/-- Coupled atomic mask polynomial $\tilde{f}_r = f_r + L_T(\mathrm{Dec}(p - p'))$ (Eq. 12). -/
noncomputable def coupledAtomicPoly {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' f_r : Polynomial B) : Polynomial B :=
  f_r + canonicalLift F e T hα_inj hα_ne (decodePoly F e (p - p'))

lemma coupledAtomicPoly_def {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' f_r : Polynomial B) :
    coupledAtomicPoly F e T hα_inj hα_ne p p' f_r =
      f_r + canonicalLift F e T hα_inj hα_ne (decodePoly F e (p - p')) := by rfl

/-- Coupled compact mask polynomial $\tilde{g}_r = g_r + p - p'$ (Eq. 12). -/
noncomputable def coupledCompactPoly (p p' g_r : Polynomial B) : Polynomial B := g_r + p - p'

lemma coupledCompactPoly_def (p p' g_r : Polynomial B) :
    coupledCompactPoly p p' g_r = g_r + p - p' := by rfl

/-- The affine coupling map $(f_r, g_r) \mapsto (\tilde{f}_r, \tilde{g}_r)$ (Eq. 12). -/
noncomputable def matchedPairCoupling {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) (fg : Polynomial B × Polynomial B) : Polynomial B × Polynomial B :=
  (coupledAtomicPoly F e T hα_inj hα_ne p p' fg.1, coupledCompactPoly p p' fg.2)

/-- The involutive bijection on polynomial pairs induced by the Eq. (12) coupling map. -/
noncomputable def matchedPairCouplingEquiv {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) :
    (Polynomial B × Polynomial B) ≃ (Polynomial B × Polynomial B) where
  toFun := matchedPairCoupling F e T hα_inj hα_ne p p'
  invFun := matchedPairCoupling F e T hα_inj hα_ne p' p
  left_inv fg := by
    refine Prod.ext ?_ (by dsimp [matchedPairCoupling, coupledCompactPoly]; ring)
    dsimp [matchedPairCoupling, coupledAtomicPoly]
    rw [show p' - p = -(p - p') by ring, decodePoly_neg, canonicalLift_neg, add_neg_cancel_right]
  right_inv fg := by
    refine Prod.ext ?_ (by dsimp [matchedPairCoupling, coupledCompactPoly]; ring)
    dsimp [matchedPairCoupling, coupledAtomicPoly]
    rw [show p - p' = -(p' - p) by ring, decodePoly_neg, canonicalLift_neg, add_neg_cancel_right]

@[simp, grind =] theorem evalOnCoalition_coupledAtomicPoly {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' f_r : Polynomial B) :
    evalOnCoalition α T (coupledAtomicPoly F e T hα_inj hα_ne p p' f_r) =
      evalOnCoalition α T f_r := by
  rw [coupledAtomicPoly, evalOnCoalition_add, evalOnCoalition_canonicalLift, add_zero]

theorem evalOnCoalition_coupledCompactPoly {n : ℕ} (α : Fin n → B) (T : Finset (Fin n))
    {p p' : Polynomial B} (hp : evalOnCoalition α T p = evalOnCoalition α T p')
    (g_r : Polynomial B) :
    evalOnCoalition α T (coupledCompactPoly p p' g_r) = evalOnCoalition α T g_r := by
  rw [coupledCompactPoly, add_sub_assoc, evalOnCoalition_add, evalOnCoalition_sub, hp, sub_self,
    add_zero]

theorem decodePoly_coupledAtomicPoly_eq_coupledCompactPoly {n : ℕ} {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (p p' : Polynomial B)
    {f_r g_r : Polynomial B} (hfg : decodePoly F e f_r = decodePoly F e g_r) :
    decodePoly F e (coupledAtomicPoly F e T hα_inj hα_ne p p' f_r) =
      decodePoly F e (coupledCompactPoly p p' g_r) := by
  rw [coupledAtomicPoly, coupledCompactPoly, add_sub_assoc, decodePoly_add, decodePoly_add,
    decodePoly_canonicalLift hF hF_deg he, hfg]

@[simp, grind =] theorem coupled_opening_eq (p p' g_r : Polynomial B) :
    p' + coupledCompactPoly p p' g_r = p + g_r := by rw [coupledCompactPoly_def]; ring

theorem wireInvariant_preserved_of_coupling {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' f_U f_r : Polynomial B) :
    (f_U - f_r) - (f_U - coupledAtomicPoly F e T hα_inj hα_ne p p' f_r) =
      coupledAtomicPoly F e T hα_inj hα_ne p p' f_r - f_r ∧
    WireInvariant F e T hα_inj hα_ne (f_U - f_r)
      (f_U - coupledAtomicPoly F e T hα_inj hα_ne p p' f_r)
      (decodePoly F e p) (decodePoly F e p') := by
  have hsub : (f_U - f_r) - (f_U - coupledAtomicPoly F e T hα_inj hα_ne p p' f_r) =
      coupledAtomicPoly F e T hα_inj hα_ne p p' f_r - f_r := by ring
  refine ⟨hsub, ?_⟩
  rw [WireInvariant, hsub, coupledAtomicPoly, add_sub_cancel_left, ← decodePoly_sub]

theorem compactPoly_decodePoly_divByMonic_eq {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (q : Polynomial B) :
    compactPoly F e (decodePoly F e q) ((q %ₘ Polynomial.X ^ (2 * e - 1)) /ₘ F)
      (q /ₘ Polynomial.X ^ (2 * e - 1)) = q := by
  rw [compactPoly_def, decodePoly_def, polyRep_mk hF, Polynomial.modByMonic_add_div _ F,
    Polynomial.modByMonic_add_div q (Polynomial.X ^ (2 * e - 1))]

/-- Representation of the matched-pair coupling Eq. (12) on `MatchedSharingPair F`. -/
noncomputable def matchedSharingPairCoupling {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) (pair : MatchedSharingPair F) : MatchedSharingPair F where
  r := pair.r + decodePoly F e (p - p')
  z := pair.z + canonicalLiftNoise F e T hα_inj hα_ne (decodePoly F e (p - p'))
  ρ := pair.ρ + ((p - p') %ₘ Polynomial.X ^ (2 * e - 1)) /ₘ F
  Z := pair.Z + (p - p') /ₘ Polynomial.X ^ (2 * e - 1)

@[simp] lemma matchedSharingPairCoupling_r {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) (pair : MatchedSharingPair F) :
    (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).r =
      pair.r + decodePoly F e (p - p') := by rfl

@[simp] lemma matchedSharingPairCoupling_z {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) (pair : MatchedSharingPair F) :
    (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).z =
      pair.z + canonicalLiftNoise F e T hα_inj hα_ne (decodePoly F e (p - p')) := by rfl

/-- The kernel shift polynomial pair `(L_T(Dec(p - p')), p - p')` added by Eq. (12). -/
noncomputable def couplingShiftPolyPair {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) : Polynomial B × Polynomial B :=
  (canonicalLift F e T hα_inj hα_ne (decodePoly F e (p - p')), p - p')

lemma couplingShiftPolyPair_def {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) :
    couplingShiftPolyPair F e T hα_inj hα_ne p p' =
      (canonicalLift F e T hα_inj hα_ne (decodePoly F e (p - p')), p - p') := by rfl

/-- When $p, p' \in B[X]_{< 2d + 1}$ agree on $T$ and $|T| \le d - 2e + 2$, the Eq. (12) coupling
shift `(L_T(Dec(p - p')), p - p')` lies in `boundedJointEvalKernel F e d α T`. -/
theorem couplingShiftPolyPair_mem_boundedKernel {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {T : Finset (Fin n)} (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    {p p' : Polynomial B} (hp : p ∈ Polynomial.degreeLT B (2 * d + 1))
    (hp' : p' ∈ Polynomial.degreeLT B (2 * d + 1))
    (hE : evalOnCoalition α T p = evalOnCoalition α T p') :
    couplingShiftPolyPair F e T hα_inj hα_ne p p' ∈ boundedJointEvalKernel F e d α T := by
  have hsub : p - p' ∈ Polynomial.degreeLT B (2 * d + 1) := Submodule.sub_mem _ hp hp'
  have hdec := decodePoly_canonicalLift hF hF_deg he T hα_inj hα_ne (decodePoly F e (p - p'))
  refine ⟨⟨canonicalLift_mem_degreeLT hF hF_deg hd hT hα_inj hα_ne _, ?_, hsub, hdec⟩,
    ⟨hdec, evalOnCoalition_canonicalLift F e T hα_inj hα_ne _,
     by dsimp [couplingShiftPolyPair]; rw [evalOnCoalition_sub, hE, sub_self]⟩⟩
  dsimp [couplingShiftPolyPair]
  rw [hdec, canonicalLift_def, ← extractLowCoeffs_def]
  exact extractLowCoeffs_two_mul_sub_one_atomicPoly hF hF_deg he _ _

/-- The involutive bijection on `MatchedSharingPair F` induced by the Eq. (12) coupling map. -/
noncomputable def matchedSharingPairCouplingEquiv {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) : MatchedSharingPair F ≃ MatchedSharingPair F where
  toFun := matchedSharingPairCoupling F e T hα_inj hα_ne p p'
  invFun := matchedSharingPairCoupling F e T hα_inj hα_ne p' p
  left_inv pair := by
    cases pair; dsimp [matchedSharingPairCoupling]
    rw [show p' - p = -(p - p') by ring, decodePoly_neg, canonicalLiftNoise_neg,
      Polynomial.neg_modByMonic, Polynomial.neg_divByMonic, Polynomial.neg_divByMonic]
    simp only [add_neg_cancel_right]
  right_inv pair := by
    cases pair; dsimp [matchedSharingPairCoupling]
    rw [show p - p' = -(p' - p) by ring, decodePoly_neg, canonicalLiftNoise_neg,
      Polynomial.neg_modByMonic, Polynomial.neg_divByMonic, Polynomial.neg_divByMonic]
    simp only [add_neg_cancel_right]

theorem atomicPoly_matchedSharingPairCoupling {n : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) (pair : MatchedSharingPair F) :
    atomicPoly F e (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).r
      (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).z =
      coupledAtomicPoly F e T hα_inj hα_ne p p' (atomicPoly F e pair.r pair.z) := by
  dsimp [matchedSharingPairCoupling, coupledAtomicPoly, canonicalLift]
  exact atomicPoly_add F e pair.r _ pair.z _

theorem compactPoly_matchedSharingPairCoupling {n : ℕ} {F : Polynomial B} (hF : F.Monic)
    (e : ℕ) (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α)
    (hα_ne : ∀ i, α i ≠ 0) (p p' : Polynomial B) (pair : MatchedSharingPair F) :
    compactPoly F e (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).r
      (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).ρ
      (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).Z =
      coupledCompactPoly p p' (compactPoly F e pair.r pair.ρ pair.Z) := by
  dsimp [matchedSharingPairCoupling, coupledCompactPoly]
  rw [compactPoly_add, compactPoly_decodePoly_divByMonic_eq hF (p - p'), add_sub_assoc]

theorem matchedSharingPairCoupling_valid {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {T : Finset (Fin n)} (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    {p p' : Polynomial B} (hp : p ∈ Polynomial.degreeLT B (2 * d + 1))
    (hp' : p' ∈ Polynomial.degreeLT B (2 * d + 1))
    {pair : MatchedSharingPair F} (hpair : pair.Valid e d) :
    (matchedSharingPairCoupling F e T hα_inj hα_ne p p' pair).Valid e d := by
  have hsub : p - p' ∈ Polynomial.degreeLT B (2 * d + 1) := Submodule.sub_mem _ hp hp'
  refine ⟨Submodule.add_mem _ hpair.1
      (canonicalLiftNoise_mem_degreeLT F hT hα_inj hα_ne (decodePoly F e (p - p'))),
    Submodule.add_mem _ hpair.2.1 (divByMonic_mem_degreeLT hF hF_deg ?_),
    Submodule.add_mem _ hpair.2.2 (divByMonic_mem_degreeLT (Polynomial.monic_X_pow (2 * e - 1))
      (Polynomial.natDegree_X_pow (2 * e - 1)) ?_)⟩
  · have hcast : ((e + (e - 1) : ℕ) : WithBot ℕ) = (2 * e - 1 : ℕ) := by
      exact_mod_cast (by omega : e + (e - 1) = 2 * e - 1)
    rw [hcast, ← Polynomial.degree_X_pow (R := B) (2 * e - 1)]
    exact Polynomial.degree_modByMonic_lt (p - p') (Polynomial.monic_X_pow (2 * e - 1))
  · have hcast : (((2 * e - 1) + (2 * d - (2 * e - 1) + 1) : ℕ) : WithBot ℕ) = (2 * d + 1 : ℕ) := by
      exact_mod_cast (by omega : (2 * e - 1) + (2 * d - (2 * e - 1) + 1) = 2 * d + 1)
    rw [hcast]; exact Polynomial.mem_degreeLT.mp hsub

/-- Adding the `matchedPolyEquiv.symm` of a bounded-kernel shift `(L_T(Dec(p - p')), p - p')` to a
`ValidMatchedPairTape` produces the exact `matchedSharingPairCoupling` on `.toPair`. -/
theorem toPair_add_couplingShift {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {T : Finset (Fin n)} (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    {p p' : Polynomial B} (hp : p ∈ Polynomial.degreeLT B (2 * d + 1))
    (hp' : p' ∈ Polynomial.degreeLT B (2 * d + 1))
    (hE : evalOnCoalition α T p = evalOnCoalition α T p')
    (t : ValidMatchedPairTape F e d) :
    (t + (matchedPolyEquiv hF hF_deg he hd).symm
      ⟨couplingShiftPolyPair F e T hα_inj hα_ne p p',
       ((mem_boundedJointEvalKernel_iff F e d α T _).mp
         (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne hp hp' hE)).1⟩
      ).toPair = matchedSharingPairCoupling F e T hα_inj hα_ne p p' t.toPair := by
  have hmem := (mem_boundedJointEvalKernel_iff F e d α T _).mp
    (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne hp hp' hE)
  set eM := matchedPolyEquiv hF hF_deg he hd
  set s := eM.symm ⟨couplingShiftPolyPair F e T hα_inj hα_ne p p', hmem.1⟩
  have hs_val :
      (atomicPoly F e s.1 s.2.1.1, compactPoly F e s.1 s.2.2.1.1 s.2.2.2.1) =
        (canonicalLift F e T hα_inj hα_ne (decodePoly F e (p - p')), p - p') := by
    have h := congrArg Subtype.val
      (eM.apply_symm_apply ⟨couplingShiftPolyPair F e T hα_inj hα_ne p p', hmem.1⟩)
    rw [matchedPolyEquiv_val] at h
    exact h
  have hf_eq : atomicPoly F e s.1 s.2.1.1 =
      canonicalLift F e T hα_inj hα_ne (decodePoly F e (p - p')) := congrArg Prod.fst hs_val
  have hg_eq : compactPoly F e s.1 s.2.2.1.1 s.2.2.2.1 = p - p' := congrArg Prod.snd hs_val
  have hr : s.1 = decodePoly F e (p - p') := by
    have h := congrArg (decodePoly F e) hf_eq
    rw [decodePoly_atomicPoly hF hF_deg he, decodePoly_canonicalLift hF hF_deg he] at h
    exact h
  have hz : s.2.1.1 = canonicalLiftNoise F e T hα_inj hα_ne (decodePoly F e (p - p')) := by
    rw [hr, canonicalLift_def, atomicPoly_def, atomicPoly_def, add_right_inj] at hf_eq
    exact mul_left_cancel₀ (Polynomial.monic_X_pow (2 * e - 1)).ne_zero hf_eq
  have hρZ :
      (s.2.2.1.1 = ((p - p') %ₘ Polynomial.X ^ (2 * e - 1)) /ₘ F) ∧
      (s.2.2.2.1 = (p - p') /ₘ Polynomial.X ^ (2 * e - 1)) := by
    have hsub : p - p' ∈ Polynomial.degreeLT B (2 * d + 1) := Submodule.sub_mem _ hp hp'
    have hdivX : (p - p') /ₘ Polynomial.X ^ (2 * e - 1) = s.2.2.2.1 := by
      rw [← hg_eq]
      refine (Polynomial.div_modByMonic_unique s.2.2.2.1 (polyRep F s.1 + F * s.2.2.1.1)
        (Polynomial.monic_X_pow (2 * e - 1)) ⟨by rw [compactPoly_def], ?_⟩).1
      rw [Polynomial.degree_X_pow]
      exact degree_polyRep_add_mul_lt hF hF_deg he s.1 s.2.2.1.2
    have hmodX : (p - p') %ₘ Polynomial.X ^ (2 * e - 1) = polyRep F s.1 + F * s.2.2.1.1 := by
      rw [← hg_eq]
      exact compactPoly_mod_X_pow hF hF_deg he s.1 s.2.2.1.2 s.2.2.2.1
    have hdivF : ((p - p') %ₘ Polynomial.X ^ (2 * e - 1)) /ₘ F = s.2.2.1.1 := by
      rw [hmodX]
      refine (Polynomial.div_modByMonic_unique s.2.2.1.1 (polyRep F s.1) hF ⟨rfl, ?_⟩).1
      rw [Polynomial.degree_eq_natDegree hF.ne_zero, hF_deg]
      exact degree_polyRep_lt hF hF_deg s.1
    exact ⟨hdivF.symm, hdivX.symm⟩
  change MatchedSharingPair.mk (t.1 + s.1) (t.2.1.1 + s.2.1.1) (t.2.2.1.1 + s.2.2.1.1)
    (t.2.2.2.1 + s.2.2.2.1) = _
  dsimp only [matchedSharingPairCoupling]
  rw [hr, hz, hρZ.1, hρZ.2]; rfl

end WireInvariantAndCoupling

end

end Papers.arxiv_2610_27609
