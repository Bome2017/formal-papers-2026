module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl
public import Papers.arxiv_2603_21325.RadialIdentities
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Similarity-Transformed Dunkl Operators and Deformed Spherical Harmonics

Formalizes `\nabla'_i = \phi^{-1} \nabla_i \phi`, `MvPolynomial.dunklOp`, deformed harmonics
`h_m` and `h^{\mathrm{sym}}_k`, `\eqref{dep}`, and `\pi^2(\phi h) = 0`
(`dynCoul-archiv-final.tex` §5.1).
-/

namespace Papers.arxiv_2603_21325
public section
open scoped ContDiff

private lemma regFun_sum_extend {N : ℕ} {ι : Type*} (s : Finset ι) (F : ι → RegFun N)
    (x : EuclideanSpace ℝ (Fin N)) : (∑ i ∈ s, F i).extend x = ∑ i ∈ s, (F i).extend x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RegFun.extend_add, ih]
private lemma contDiffOn_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {t : Set E} (hf : ∀ a ∈ s, ContDiffOn ℝ ∞ (f a) t) :
    ContDiffOn ℝ ∞ (fun x ↦ ∏ a ∈ s, f a x) t := by
  classical induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using
    (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private lemma permOp_mul_reg {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b : RegFun N) :
    permOp σ (a * b) = permOp σ a * permOp σ b := by
  apply RegFun.ext_mem; intro x _; simp

/-! ### Calogero--Jastrow Coupling and Similarity Factor -/

/-- Calogero interaction coupling `c_g = (1/2) g N (N - 1)` (`\eqref{cg}`). -/
noncomputable def calogeroCoupling (N : ℕ) (g : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g * (N : ℝ) * ((N : ℝ) - 1)
theorem calogeroCoupling_def (N : ℕ) (g : ℝ) :
    calogeroCoupling N g = (1 / 2 : ℝ) * g * (N : ℝ) * ((N : ℝ) - 1) := by rw [calogeroCoupling]
private noncomputable def jastrowRaw (N : ℕ) (g : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), ((x p.1 - x p.2) ^ 2) ^ (g / 2)
private lemma contDiffOn_jastrowRaw (N : ℕ) (g : ℝ) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ (jastrowRaw N g x : ℂ)) (regDomain N) :=
  Complex.ofRealCLM.contDiff.contDiffOn.comp (contDiffOn_finset_prod
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) fun p hp x hx ↦
      ((Real.contDiffAt_rpow_const_of_ne (pow_ne_zero 2 (sub_ne_zero.mpr
        ((mem_regDomain_iff.mp hx).2 p.1 p.2 (Finset.mem_filter.mp hp).2.ne)))).comp x
        ((EuclideanSpace.proj p.1 - EuclideanSpace.proj p.2 :
          EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.pow 2).contDiffAt).contDiffWithinAt)
    (Set.mapsTo_univ _ _)
/-- Calogero--Jastrow factor `\phi(x) = \prod_{i < j} |x_i - x_j|^g` (`\eqref{phi}`). -/
noncomputable def calogeroJastrowFun (N : ℕ) (g : ℝ) : RegFun N :=
  mkRegFun (fun x ↦ (jastrowRaw N g x : ℂ)) (contDiffOn_jastrowRaw N g)
theorem calogeroJastrowFun_apply_of_mem {N : ℕ} (g : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (calogeroJastrowFun N g).extend x = ((∏ i : Fin N,
    ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), |x i - x j| ^ g : ℝ) : ℂ) := by
  rw [calogeroJastrowFun, mkRegFun_apply_of_mem _ _ hx, jastrowRaw, Finset.prod_filter,
    Fintype.prod_prod_type]; congr 1; simp_rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
  · rfl
/-- Inverse Calogero--Jastrow factor `\phi(x)^{-1} = \prod_{i < j} |x_i - x_j|^{-g}`. -/
noncomputable def calogeroJastrowInvFun (N : ℕ) (g : ℝ) : RegFun N := calogeroJastrowFun N (-g)
theorem calogeroJastrowInvFun_def (N : ℕ) (g : ℝ) :
    calogeroJastrowInvFun N g = calogeroJastrowFun N (-g) := by rw [calogeroJastrowInvFun]
@[simp] theorem calogeroJastrowFun_mul_inv (N : ℕ) (g : ℝ) :
    calogeroJastrowFun N g * calogeroJastrowInvFun N g = 1 := by
  apply RegFun.ext_mem; intro x hx
  simp only [RegFun.extend_mul, calogeroJastrowInvFun_def,
    calogeroJastrowFun_apply_of_mem _ hx, RegFun.extend_one_of_mem hx, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
    rw [← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr
      ((mem_regDomain_iff.mp hx).2 i j (Finset.mem_filter.mp hj).2.ne))), add_neg_cancel,
      Real.rpow_zero]
@[simp] theorem calogeroJastrowInv_mul_fun (N : ℕ) (g : ℝ) :
    calogeroJastrowInvFun N g * calogeroJastrowFun N g = 1 := by
  rw [mul_comm, calogeroJastrowFun_mul_inv]
/-- Multiplication operator by `\phi(x)` on `RegFun N`. -/
noncomputable def calogeroJastrowOp (N : ℕ) (g : ℝ) : Op N := mulRegOp (calogeroJastrowFun N g)
theorem calogeroJastrowOp_def (N : ℕ) (g : ℝ) :
    calogeroJastrowOp N g = mulRegOp (calogeroJastrowFun N g) := by rw [calogeroJastrowOp]
@[simp] theorem calogeroJastrowOp_apply (N : ℕ) (g : ℝ) (f : RegFun N) :
    calogeroJastrowOp N g f = calogeroJastrowFun N g * f := by
  apply RegFun.ext_mem; intro x _
  rw [calogeroJastrowOp_def, mulRegOp_apply, RegFun.extend_mul]
/-- Multiplication operator by `\phi(x)^{-1}` on `RegFun N`. -/
noncomputable def calogeroJastrowInvOp (N : ℕ) (g : ℝ) : Op N :=
  mulRegOp (calogeroJastrowInvFun N g)
theorem calogeroJastrowInvOp_def (N : ℕ) (g : ℝ) :
    calogeroJastrowInvOp N g = mulRegOp (calogeroJastrowInvFun N g) := by rw [calogeroJastrowInvOp]
@[simp] theorem calogeroJastrowInvOp_apply (N : ℕ) (g : ℝ) (f : RegFun N) :
    calogeroJastrowInvOp N g f = calogeroJastrowInvFun N g * f := by
  apply RegFun.ext_mem; intro x _
  rw [calogeroJastrowInvOp_def, mulRegOp_apply, RegFun.extend_mul]
@[simp] theorem calogeroJastrowOp_mul_inv (N : ℕ) (g : ℝ) :
    calogeroJastrowOp N g * calogeroJastrowInvOp N g = 1 := by
  rw [calogeroJastrowOp_def, calogeroJastrowInvOp_def, mulRegOp_mul]; simp [mulRegOp_one]
@[simp] theorem calogeroJastrowInv_mul_op (N : ℕ) (g : ℝ) :
    calogeroJastrowInvOp N g * calogeroJastrowOp N g = 1 := by
  rw [calogeroJastrowOp_def, calogeroJastrowInvOp_def, mulRegOp_mul]; simp [mulRegOp_one]
theorem permOp_calogeroJastrowFun {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) :
    permOp σ (calogeroJastrowFun N g) = calogeroJastrowFun N g := by
  apply RegFun.ext_mem; intro x hx
  rw [permOp_apply, calogeroJastrowFun, mkRegFun_apply_of_mem _ _
    (mem_regDomain_permVec hx σ⁻¹), mkRegFun_apply_of_mem _ _ hx]; congr 1
  let s₁ := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  let s₂ := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1
  let s₀ := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2
  let K (y : EuclideanSpace ℝ (Fin N)) (p : Fin N × Fin N) : ℝ := ((y p.1 - y p.2) ^ 2) ^ (g / 2)
  have hsq (y : EuclideanSpace ℝ (Fin N)) : jastrowRaw N g y ^ 2 = ∏ p ∈ s₀, K y p := by
    have h2 : ∏ p ∈ s₂, K y p = ∏ p ∈ s₁, K y p := Finset.prod_equiv (Equiv.prodComm _ _)
      (fun p ↦ by simp [s₁, s₂]) fun p _ ↦ by
        simp only [K, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; congr 1; ring
    have hu : s₀ = s₁ ∪ s₂ := by
      ext p; simp only [s₀, s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_iff_lt_or_gt]
    rw [jastrowRaw, sq, hu, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm), h2]
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)).mp ((hsq _).trans ((Finset.prod_equiv
    (Equiv.prodCongr σ σ) (fun p ↦ by simp [s₀]) fun p _ ↦ by
      simp [K, permVec_apply, Equiv.Perm.inv_def]).trans (hsq _).symm))
theorem permOp_calogeroJastrowOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) :
    permOp σ * calogeroJastrowOp N g = calogeroJastrowOp N g * permOp σ := by
  apply op_ext; intro f x _; simp [mul_apply_eq_comp, permOp_mul_reg, permOp_calogeroJastrowFun]
theorem permOp_calogeroJastrowInvOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) :
    permOp σ * calogeroJastrowInvOp N g = calogeroJastrowInvOp N g * permOp σ := by
  rw [calogeroJastrowInvOp_def, calogeroJastrowInvFun_def, ← calogeroJastrowOp_def,
    permOp_calogeroJastrowOp]
theorem swapOp_calogeroJastrowOp {N : ℕ} (a b : Fin N) (g : ℝ) :
    swapOp a b * calogeroJastrowOp N g = calogeroJastrowOp N g * swapOp a b := by
  rw [swapOp_def, permOp_calogeroJastrowOp]

private lemma hasFDerivAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (u : ι → E → ℝ) (u' : ι → E →L[ℝ] ℝ) (x : E)
    (hu : ∀ a ∈ s, HasFDerivAt (u a) (u' a) x) (hne : ∀ a ∈ s, u a x ≠ 0) :
    HasFDerivAt (fun y ↦ ∏ a ∈ s, u a y) ((∏ a ∈ s, u a x) • ∑ a ∈ s, (u a x)⁻¹ • u' a) x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
    have hmul := (hu a (Finset.mem_insert_self a s)).mul (ih (fun b hb ↦ hu b
      (Finset.mem_insert_of_mem hb)) (fun b hb ↦ hne b (Finset.mem_insert_of_mem hb)))
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      Finset.prod_insert ha)).congr_fderiv ?_; ext v
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, add_apply, smul_apply, sum_apply,
      smul_eq_mul, Finset.mul_sum, mul_add]
    have ha0 := hne a (Finset.mem_insert_self a s); field_simp; ring

theorem pderivOp_calogeroJastrowFun {N : ℕ} (k : Fin N) (g : ℝ) :
    pderivOp k (calogeroJastrowFun N g) =
      (g : ℂ) • ((∑ j ∈ Finset.univ.erase k, invDiffFun N k j) * calogeroJastrowFun N g) := by
  apply RegFun.ext_mem; intro x hx
  let s : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let u (p : Fin N × Fin N) (y : EuclideanSpace ℝ (Fin N)) : ℝ := ((y p.1 - y p.2) ^ 2) ^ (g / 2)
  let u' (p : Fin N × Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    (g * u p x * (x p.1 - x p.2)⁻¹) • (EuclideanSpace.proj p.1 - EuclideanSpace.proj p.2)
  have hd {p : Fin N × Fin N} (hp : p ∈ s) : x p.1 - x p.2 ≠ 0 :=
    sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 p.1 p.2 (Finset.mem_filter.mp hp).2.ne)
  have hne {p : Fin N × Fin N} (hp : p ∈ s) : u p x ≠ 0 :=
    (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hd hp)) _).ne'
  have hu (p : Fin N × Fin N) (hp : p ∈ s) : HasFDerivAt (u p) (u' p) x := by
    let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj p.1 - EuclideanSpace.proj p.2
    refine ((by simp_rw [sq]; exact L.hasFDerivAt.mul L.hasFDerivAt : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (y p.1 - y p.2) ^ 2) ((x p.1 - x p.2) • L +
        (x p.1 - x p.2) • L) x).rpow_const (p := g / 2) (Or.inl (pow_ne_zero 2
      (hd hp)))).congr_fderiv ?_
    ext v; simp only [u', L, smul_apply, add_apply, sub_apply, PiLp.proj_apply, smul_eq_mul,
      Real.rpow_sub (sq_pos_of_ne_zero (hd hp)) (g / 2) 1, Real.rpow_one]
    have := hd hp; field_simp; ring
  rw [pderivOp_eq_of_eqOn k hx (fun y hy ↦ by
    rw [calogeroJastrowFun, mkRegFun_apply_of_mem _ _ hy]; rfl) (Complex.ofRealCLM.hasFDerivAt.comp
    x (hasFDerivAt_finset_prod s u u' x hu fun _ hp ↦ hne hp))]
  have hterm (p : Fin N × Fin N) (hp : p ∈ s) : (u p x)⁻¹ * u' p (basisVec k) = g *
      ((if p.1 = k then (x k - x p.2)⁻¹ else 0) + (if p.2 = k then (x k - x p.1)⁻¹ else 0)) := by
    simp only [u', smul_apply, sub_apply, PiLp.proj_apply, basisVec_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_left_comm _ g, inv_mul_cancel₀ (hne hp), mul_one, mul_assoc]
    congr 1; by_cases h1 : p.1 = k <;> by_cases h2 : p.2 = k
    · exact False.elim ((Finset.mem_filter.mp hp).2.ne (h1.trans h2.symm))
    · simp [h1, h2]
    · rw [h2, ← neg_sub (x k) (x p.1), inv_neg]; simp [h1]
    · simp [h1, h2]
  have hsum : (∑ p ∈ s, (u p x)⁻¹ * u' p (basisVec k)) =
      g * ∑ j ∈ Finset.univ.erase k, (x k - x j)⁻¹ := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
    congr 1; rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (by by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hij : i < j <;> simp [hi, hj,
        hij] : (if i < j then (if i = k then (x k - x j)⁻¹ else 0) + (if j = k then
          (x k - x i)⁻¹ else 0) else 0) = (if i = k then (if k < j then (x k - x j)⁻¹ else 0)
          else 0) + (if j = k then (if i < k then (x k - x i)⁻¹ else 0) else 0))]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if i = k then _ else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_add_distrib,
      ← Finset.filter_ne' Finset.univ k, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ (lt_trichotomy j k).elim
      (fun h ↦ by simp [h, h.ne, h.not_gt]) fun h ↦ h.elim (fun h ↦ by simp [h])
      fun h ↦ by simp [h, h.ne', h.not_gt]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, sum_apply,
    smul_eq_mul, RegFun.extend_smul, RegFun.extend_mul, regFun_sum_extend]
  rw [Complex.ofReal_mul, show ((∏ p ∈ s, u p x : ℝ) : ℂ) = (calogeroJastrowFun N g).extend x by
    rw [calogeroJastrowFun, mkRegFun_apply_of_mem _ _ hx]; rfl, hsum, Complex.ofReal_mul,
    Complex.ofReal_sum]; push_cast
  rw [Finset.sum_congr rfl fun j hj ↦ (by
    rw [invDiffFun_apply_of_mem (Finset.mem_erase.mp hj).1.symm hx]; push_cast; rfl :
      ((x k : ℂ) - (x j : ℂ))⁻¹ = (invDiffFun N k j).extend x)]; ring

theorem pderivOp_calogeroJastrow_mul {N : ℕ} (k : Fin N) (g : ℝ) (f : RegFun N) :
    pderivOp k (calogeroJastrowFun N g * f) = calogeroJastrowFun N g *
      (pderivOp k f + (g : ℂ) • ∑ j ∈ Finset.univ.erase k, invDiffOp k j f) := by
  rw [pderivOp_mulReg, pderivOp_calogeroJastrowFun, mul_add, mul_smul_comm, add_comm
    (calogeroJastrowFun N g * _), smul_mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
    apply RegFun.ext_mem; intro x _
    simp only [RegFun.extend_mul, invDiffOp_def, mulRegOp_apply]; ring

/-- Euler dilation on `\phi f`: `(r\partial_r)(\phi f) = c_g \phi f + \phi (r\partial_r) f`. -/
theorem eulerOp_calogeroJastrow_mul (N : ℕ) (g : ℝ) (f : RegFun N) :
    eulerOp N (calogeroJastrowFun N g * f) = (calogeroCoupling N g : ℂ) •
      (calogeroJastrowFun N g * f) + calogeroJastrowFun N g * eulerOp N f := by
  rw [eulerOp_def, LinearMap.sum_apply]
  have hterm (k : Fin N) : (coordOp k * pderivOp k) (calogeroJastrowFun N g * f) =
      calogeroJastrowFun N g * (coordOp k * pderivOp k) f + (g : ℂ) • (calogeroJastrowFun N g *
        ∑ j ∈ Finset.univ.erase k, (coordOp k * invDiffOp k j) f) := by
    rw [mul_apply_eq_comp, pderivOp_calogeroJastrow_mul, show ∀ b, coordOp k (calogeroJastrowFun
      N g * b) = calogeroJastrowFun N g * coordOp k b from fun b ↦ by
        apply RegFun.ext_mem; intro x _; simp; ring,
      map_add, map_smul, map_sum, mul_add, mul_smul_comm]; rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← LinearMap.sum_apply, ← eulerOp_def, ← Finset.smul_sum, ← Finset.mul_sum]
  have hsum : (∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, coordOp k * invDiffOp k j) =
      (((1 / 2 : ℝ) * (N : ℝ) * ((N : ℝ) - 1) : ℝ) : ℂ) • (1 : Op N) := by
    refine smul_right_injective (Op N) (by norm_num : (2 : ℂ) ≠ 0) ?_; dsimp only; rw [two_smul]
    nth_rw 2 [show (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coordOp i * invDiffOp i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coordOp j * invDiffOp j i by
      simp_rw [← Finset.filter_ne' Finset.univ _, Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : i = j <;> simp [h, ne_comm]]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [invDiffOp_swap_indices j i, mul_neg, ← sub_eq_add_neg, ← sub_mul,
        coordDiff_mul_invDiffOp (Finset.mem_erase.mp hj).1.symm]]
    simp only [smul_smul]
    cases N with
    | zero => simp
    | succ n => simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; congr 1; ring
  have hev := congrArg (fun A : Op N ↦ A f) hsum
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self] at hev
  rw [hev, mul_smul_comm, smul_smul, ← Complex.ofReal_mul, show g * ((1 / 2 : ℝ) * (N : ℝ) *
    ((N : ℝ) - 1)) = calogeroCoupling N g by rw [calogeroCoupling_def]; ring, add_comm]

/-! ### Similarity-Transformed Dunkl Operators `\nabla'_i` -/

/-- Transformed Dunkl derivative `\nabla'_i = \phi^{-1}\nabla_i\phi` (`\eqref{du'}`). -/
noncomputable def dunklPrimeOp {N : ℕ} (g : ℝ) (i : Fin N) : Op N :=
  pderivOp i + (g : ℂ) • ∑ j ∈ Finset.univ.erase i, invDiffOp i j * (1 - swapOp i j)
theorem dunklPrimeOp_def {N : ℕ} (g : ℝ) (i : Fin N) : dunklPrimeOp g i =
    pderivOp i + (g : ℂ) • ∑ j ∈ Finset.univ.erase i, invDiffOp i j * (1 - swapOp i j) := by
  rw [dunklPrimeOp]
private lemma cj_conj_mul {N : ℕ} (g : ℝ) (A B : Op N) :
    (calogeroJastrowInvOp N g * A * calogeroJastrowOp N g) * (calogeroJastrowInvOp N g * B *
      calogeroJastrowOp N g) = calogeroJastrowInvOp N g * (A * B) * calogeroJastrowOp N g := by
  simp only [mul_assoc]
  rw [← mul_assoc (calogeroJastrowOp N g), calogeroJastrowOp_mul_inv, one_mul]
theorem dunklOp_mul_calogeroJastrowOp {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklOp g i * calogeroJastrowOp N g = calogeroJastrowOp N g * dunklPrimeOp g i := by
  apply op_ext; intro f x _; simp only [mul_apply_eq_comp, calogeroJastrowOp_apply]; congr 1
  rw [dunklOp_def, dunklPrimeOp_def]; simp only [LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, pderivOp_calogeroJastrow_mul, LinearMap.sum_apply, mul_apply_eq_comp,
    one_apply_eq_self, map_sub, swapOp_def, permOp_mul_reg, permOp_calogeroJastrowFun]
  simp_rw [show ∀ j b, invDiffOp i j (calogeroJastrowFun N g * b) = calogeroJastrowFun N g *
    invDiffOp i j b from fun j b ↦ by
      apply RegFun.ext_mem; intro y _
      simp only [invDiffOp_def, mulRegOp_apply, RegFun.extend_mul]; ring,
    ← Finset.mul_sum, Finset.sum_sub_distrib, mul_add, mul_smul_comm, mul_sub, smul_sub]; abel
/-- Conjugation formula `\phi^{-1} \nabla_i \phi = \nabla'_i` (`\eqref{du'}`). -/
theorem calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp {N : ℕ} (g : ℝ) (i : Fin N) :
    calogeroJastrowInvOp N g * dunklOp g i * calogeroJastrowOp N g = dunklPrimeOp g i := by
  rw [mul_assoc, dunklOp_mul_calogeroJastrowOp, ← mul_assoc, calogeroJastrowInv_mul_op, one_mul]
theorem commOp_dunklPrimeOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklPrimeOp g i) (dunklPrimeOp g j) = 0 := by
  rw [commOp_eq_zero_iff, ← calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp g i,
    ← calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp g j, cj_conj_mul, cj_conj_mul,
    commOp_eq_zero_iff.mp (commOp_dunklOp_self_comm (N := N) g i j)]
theorem permOp_dunklPrimeOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) (i : Fin N) :
    permOp σ * dunklPrimeOp g i = dunklPrimeOp g (σ i) * permOp σ := by
  rw [← calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp g i,
    ← calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp g (σ i)]
  simp only [← mul_assoc]; rw [permOp_calogeroJastrowInvOp]; simp only [mul_assoc]
  rw [← mul_assoc (permOp σ), permOp_dunklOp, mul_assoc, permOp_calogeroJastrowOp]
theorem swapOp_dunklPrimeOp {N : ℕ} (a b : Fin N) (g : ℝ) (i : Fin N) :
    swapOp a b * dunklPrimeOp g i = dunklPrimeOp g (Equiv.swap a b i) * swapOp a b := by
  rw [swapOp_def, permOp_dunklPrimeOp]
theorem commOp_dunklPrimeOp_radPowOp {N : ℕ} (g : ℝ) (i : Fin N) (α : ℝ) :
    commOp (dunklPrimeOp g i) (radPowOp N α) = (α : ℂ) • (coordOp i * radPowOp N (α - 2)) := by
  rw [dunklPrimeOp_def, commOp_add_left, commOp_pderivOp_radPowOp, commOp_smul_left,
    commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero fun j _ ↦ by rw [← commOp_def, commOp_mul_left,
      commOp_antisymm (invDiffOp i j), commOp_radPowOp_invDiffOp, neg_zero, zero_mul, add_zero,
      commOp_sub_left, commOp_one_left, zero_sub, swapOp_def, permOp_radPowOp_comm, neg_zero,
      mul_zero], smul_zero, add_zero]
private lemma calogeroJastrowInvOp_mul_eulerOp_mul (N : ℕ) (g : ℝ) :
    calogeroJastrowInvOp N g * eulerOp N * calogeroJastrowOp N g =
      eulerOp N + (calogeroCoupling N g : ℂ) • 1 := by
  have h : eulerOp N * calogeroJastrowOp N g = calogeroJastrowOp N g *
      (eulerOp N + (calogeroCoupling N g : ℂ) • 1) := by
    apply op_ext; intro f x _; simp [mul_apply_eq_comp, eulerOp_calogeroJastrow_mul]; ring
  rw [mul_assoc, h, ← mul_assoc, calogeroJastrowInv_mul_op, one_mul]
theorem commOp_eulerOp_dunklPrimeOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (eulerOp N) (dunklPrimeOp g i) = -dunklPrimeOp g i := by
  have hc : commOp ((calogeroCoupling N g : ℂ) • (1 : Op N)) (dunklPrimeOp g i) = 0 := by
    rw [commOp_smul_left, commOp_one_left, smul_zero]
  rw [← add_zero (commOp (eulerOp N) (dunklPrimeOp g i)), ← hc, ← commOp_add_left,
    ← calogeroJastrowInvOp_mul_eulerOp_mul,
    ← calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp g i, commOp_def, cj_conj_mul,
    cj_conj_mul, ← sub_mul, ← mul_sub, ← commOp_def, commOp_eulerOp_dunklOp, mul_neg, neg_mul]

/-! ### Power Sums `\mathcal{D}_q`, Dunkl Laplacian `\mathcal{D}_2`, and Radial Action -/

/-- Power sum `\mathcal{D}_q = \sum_i \nabla'_i{}^q` (`\eqref{hk}`). -/
noncomputable def powerSumDunklPrime (N : ℕ) (g : ℝ) (q : ℕ) : Op N :=
  ∑ i : Fin N, dunklPrimeOp g i ^ q
theorem powerSumDunklPrime_def (N : ℕ) (g : ℝ) (q : ℕ) :
    powerSumDunklPrime N g q = ∑ i : Fin N, dunklPrimeOp g i ^ q := by rw [powerSumDunklPrime]
/-- Transformed Dunkl Laplacian `\mathcal{D}_2 = \sum_i \nabla'_i{}^2`. -/
noncomputable def dunklPrimeLaplacian (N : ℕ) (g : ℝ) : Op N := powerSumDunklPrime N g 2
theorem dunklPrimeLaplacian_def (N : ℕ) (g : ℝ) :
    dunklPrimeLaplacian N g = powerSumDunklPrime N g 2 := by rw [dunklPrimeLaplacian]
private lemma commOp_pow_right_of_zero {N : ℕ} {A B : Op N} (h : commOp A B = 0) (k : ℕ) :
    commOp A (B ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, commOp_mul_right, ih, h]; simp
private lemma commOp_pow_of_zero {N : ℕ} {A B : Op N} (h : commOp A B = 0) (p q : ℕ) :
    commOp (A ^ p) (B ^ q) = 0 := by
  have h2 : commOp (B ^ q) A = 0 := by rw [commOp_antisymm, commOp_pow_right_of_zero h q, neg_zero]
  rw [commOp_antisymm, commOp_pow_right_of_zero h2 p, neg_zero]
private lemma commOp_listProd_right_of_zero {N : ℕ} {A : Op N} {L : List (Op N)}
    (h : ∀ B ∈ L, commOp A B = 0) : commOp A L.prod = 0 := by
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.prod_cons, commOp_mul_right, h B (by simp), ih fun C hC ↦ h C (by simp [hC])]; simp
theorem commOp_powerSumDunklPrime_dunklPrimeOp {N : ℕ} (g : ℝ) (q : ℕ) (j : Fin N) :
    commOp (powerSumDunklPrime N g q) (dunklPrimeOp g j) = 0 := by
  rw [powerSumDunklPrime_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [← commOp_def]; simpa using commOp_pow_of_zero (commOp_dunklPrimeOp g i j) q 1
theorem commOp_powerSumDunklPrime (N : ℕ) (g : ℝ) (p q : ℕ) :
    commOp (powerSumDunklPrime N g p) (powerSumDunklPrime N g q) = 0 := by
  rw [powerSumDunklPrime_def N g q, commOp_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← commOp_def, commOp_pow_right_of_zero (commOp_powerSumDunklPrime_dunklPrimeOp g p j)]
theorem permOp_powerSumDunklPrime {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℝ) (q : ℕ) :
    permOp σ * powerSumDunklPrime N g q = powerSumDunklPrime N g q * permOp σ := by
  rw [powerSumDunklPrime_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_equiv σ (by simp) fun i _ ↦ SemiconjBy.pow_right (permOp_dunklPrimeOp σ g i) q
theorem calogeroJastrowInvOp_mul_momSqOp_mul_calogeroJastrowOp (N : ℕ) (g : ℝ) :
    calogeroJastrowInvOp N g * momSqOp N g * calogeroJastrowOp N g = -dunklPrimeLaplacian N g := by
  rw [momSqOp_eq_neg_sum_dunklOp_sq, mul_neg, neg_mul, dunklPrimeLaplacian_def,
    powerSumDunklPrime_def, Finset.mul_sum, Finset.sum_mul]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by
    rw [pow_two, ← calogeroJastrowInvOp_mul_dunklOp_mul_calogeroJastrowOp g i, cj_conj_mul])
theorem momSqOp_calogeroJastrow_mul {N : ℕ} (g : ℝ) (f : RegFun N) :
    momSqOp N g (calogeroJastrowFun N g * f) =
      -(calogeroJastrowFun N g * dunklPrimeLaplacian N g f) := by
  have h : momSqOp N g * calogeroJastrowOp N g =
      calogeroJastrowOp N g * (-dunklPrimeLaplacian N g) := by
    rw [← calogeroJastrowInvOp_mul_momSqOp_mul_calogeroJastrowOp N g, ← mul_assoc,
      ← mul_assoc (calogeroJastrowOp N g), calogeroJastrowOp_mul_inv, one_mul]
  simpa [mul_apply_eq_comp] using congrArg (fun A : Op N ↦ A f) h
private lemma radPowOp_apply_eq_mul (N : ℕ) (α : ℝ) (f : RegFun N) :
    radPowOp N α f = radPowFun N α * f := by
  apply RegFun.ext_mem; intro x hx
  rw [radPowOp_apply_of_mem α f hx, RegFun.extend_mul, radPowFun_apply_of_mem α hx]

theorem dunklPrimeLaplacian_radPowFun_mul (N : ℕ) (g β : ℝ) (f : RegFun N) :
    dunklPrimeLaplacian N g (radPowFun N β * f) = radPowFun N β * dunklPrimeLaplacian N g f +
      ((β * (2 * calogeroCoupling N g + (N : ℝ) + β - 2) : ℝ) : ℂ) •
        (radPowFun N (β - 2) * f) + (2 * (β : ℂ)) • (radPowFun N (β - 2) * eulerOp N f) := by
  let φ := calogeroJastrowFun N g
  let c : ℂ := ((calogeroCoupling N g + ((N : ℝ) - 1) / 2 : ℝ))
  have hr (h : RegFun N) : radPowOp N (β - 1) (radInvOp N (φ * h)) =
      φ * (radPowFun N (β - 2) * h) := by
    rw [radInvOp_eq_radPowOp_neg_one, ← mul_apply_eq_comp, radPowOp_mul,
      show β - 1 + -1 = β - 2 by ring, radPowOp_apply_eq_mul, mul_left_comm]
  have hrm : radPowOp N (β - 1) (radMomOp N (φ * f)) =
      (-Complex.I) • (φ * (radPowFun N (β - 2) * (eulerOp N f + c • f))) := by
    rw [radMomOp_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      mul_apply_eq_comp]; dsimp only [φ] at hr ⊢
    rw [eulerOp_calogeroJastrow_mul]; simp only [map_add, map_smul]; rw [hr f, hr (eulerOp N f)]
    congr 1; apply RegFun.ext_mem; intro x _; simp [c]; ring
  have hc := congrArg (fun A : Op N ↦ A (φ * f)) (commOp_momSqOp_radPowOp N g β)
  simp only [commOp_apply, sub_eq_iff_eq_add, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, hrm, radPowOp_apply_eq_mul] at hc; dsimp only [φ] at hc
  rw [mul_left_comm (radPowFun N β), mul_left_comm (radPowFun N (β - 2)),
    momSqOp_calogeroJastrow_mul, momSqOp_calogeroJastrow_mul, show radPowFun N β *
      -(calogeroJastrowFun N g * dunklPrimeLaplacian N g f) = -(calogeroJastrowFun N g *
      (radPowFun N β * dunklPrimeLaplacian N g f)) by ring, smul_smul, show 2 * Complex.I *
      (β : ℂ) * (-Complex.I) = 2 * (β : ℂ) by linear_combination -2 * (β : ℂ) * Complex.I_mul_I,
    sub_eq_add_neg _ ((2 * (β : ℂ)) • _)] at hc
  have h0 := congrArg (fun h : RegFun N ↦ -(calogeroJastrowInvFun N g * h)) hc
  simp only [mul_add, mul_neg, mul_smul_comm, ← mul_assoc, calogeroJastrowInv_mul_fun, one_mul,
    smul_add, smul_smul, neg_neg] at h0
  rw [h0, neg_smul, show ((β * (2 * calogeroCoupling N g + (N : ℝ) + β - 2) : ℝ) : ℂ) =
    (β : ℂ) * ((β : ℂ) - 1) + 2 * (β : ℂ) * c by dsimp [c]; push_cast; ring, add_smul]; abel

private lemma eulerOp_one (N : ℕ) : eulerOp N 1 = 0 := by simp [eulerOp_def, pderivOp_one]
theorem dunklPrimeLaplacian_radPowFun (N : ℕ) (g α : ℝ) :
    dunklPrimeLaplacian N g (radPowFun N α) =
      ((α * (2 * calogeroCoupling N g + (N : ℝ) + α - 2) : ℝ) : ℂ) • radPowFun N (α - 2) := by
  have h1 : dunklPrimeLaplacian N g 1 = 0 := by
    rw [dunklPrimeLaplacian_def, powerSumDunklPrime_def, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [pow_two, mul_apply_eq_comp, show dunklPrimeOp g i (1 : RegFun N) = 0 by
      rw [dunklPrimeOp_def, LinearMap.add_apply, pderivOp_one, zero_add, LinearMap.smul_apply,
        LinearMap.sum_apply, Finset.sum_eq_zero fun j _ ↦ ?_, smul_zero]
      rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, show swapOp (N := N) i j 1 = 1
        by apply RegFun.ext_mem; intro x hx; rw [swapOp_apply,
          RegFun.extend_one_of_mem (mem_regDomain_swapVec hx i j), RegFun.extend_one_of_mem hx],
        sub_self, map_zero], map_zero]
  have h := dunklPrimeLaplacian_radPowFun_mul N g α 1
  rwa [mul_one, mul_one, h1, eulerOp_one, mul_zero, mul_zero, smul_zero, add_zero, zero_add] at h
/-- Annihilation of `r^{-2(c_g - 1) - N}` by `\mathcal{D}_2` (`dynCoul-archiv-final.tex:1129`). -/
theorem dunklPrimeLaplacian_baseRadPow_eq_zero (N : ℕ) (g : ℝ) :
    dunklPrimeLaplacian N g (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ))) = 0 := by
  rw [dunklPrimeLaplacian_radPowFun, show 2 * calogeroCoupling N g + (N : ℝ) +
    (-2 * (calogeroCoupling N g - 1) - (N : ℝ)) - 2 = 0 by ring, mul_zero, Complex.ofReal_zero,
    zero_smul]

/-! ### Polynomial Ring Embedding `mvPolyRegFun` -/

private lemma contDiffOn_mvPolyEval (N : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) (regDomain N) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiffOn_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.contDiffOn)
/-- Smooth realization of `P : MvPolynomial (Fin N) ℂ` on `regDomain N`. -/
noncomputable def mvPolyRegFun (N : ℕ) (P : MvPolynomial (Fin N) ℂ) : RegFun N :=
  mkRegFun (fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) (contDiffOn_mvPolyEval N P)
theorem mvPolyRegFun_apply_of_mem {N : ℕ} (P : MvPolynomial (Fin N) ℂ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (mvPolyRegFun N P).extend x = MvPolynomial.eval (fun i ↦ (x i : ℂ)) P := by
  rw [mvPolyRegFun, mkRegFun_apply_of_mem _ _ hx]
@[simp] theorem mvPolyRegFun_zero (N : ℕ) : mvPolyRegFun N 0 = 0 := by
  apply RegFun.ext_mem; intro x hx; rw [mvPolyRegFun_apply_of_mem _ hx, RegFun.extend_zero,
    map_zero]
@[simp] theorem mvPolyRegFun_one (N : ℕ) : mvPolyRegFun N 1 = 1 := by
  apply RegFun.ext_mem; intro x hx
  rw [mvPolyRegFun_apply_of_mem _ hx, RegFun.extend_one_of_mem hx, map_one]
@[simp] theorem mvPolyRegFun_add (N : ℕ) (P Q : MvPolynomial (Fin N) ℂ) :
    mvPolyRegFun N (P + Q) = mvPolyRegFun N P + mvPolyRegFun N Q := by
  apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_add, mvPolyRegFun_apply_of_mem _ hx, mvPolyRegFun_apply_of_mem _ hx,
    mvPolyRegFun_apply_of_mem _ hx, map_add]
@[simp] theorem mvPolyRegFun_sub (N : ℕ) (P Q : MvPolynomial (Fin N) ℂ) :
    mvPolyRegFun N (P - Q) = mvPolyRegFun N P - mvPolyRegFun N Q := by
  apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_sub, mvPolyRegFun_apply_of_mem _ hx, mvPolyRegFun_apply_of_mem _ hx,
    mvPolyRegFun_apply_of_mem _ hx, map_sub]
@[simp] theorem mvPolyRegFun_mul (N : ℕ) (P Q : MvPolynomial (Fin N) ℂ) :
    mvPolyRegFun N (P * Q) = mvPolyRegFun N P * mvPolyRegFun N Q := by
  apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_mul, mvPolyRegFun_apply_of_mem _ hx, mvPolyRegFun_apply_of_mem _ hx,
    mvPolyRegFun_apply_of_mem _ hx, map_mul]
@[simp] theorem mvPolyRegFun_smul (N : ℕ) (c : ℂ) (P : MvPolynomial (Fin N) ℂ) :
    mvPolyRegFun N (c • P) = c • mvPolyRegFun N P := by
  apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_smul, mvPolyRegFun_apply_of_mem _ hx, mvPolyRegFun_apply_of_mem _ hx,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
@[simp] theorem mvPolyRegFun_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin N) ℂ) : mvPolyRegFun N (∑ i ∈ s, F i) =
      ∑ i ∈ s, mvPolyRegFun N (F i) := by
  apply RegFun.ext_mem; intro x hx
  simp only [mvPolyRegFun_apply_of_mem _ hx, map_sum, regFun_sum_extend]
theorem coordOp_mvPolyRegFun {N : ℕ} (i : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    coordOp i (mvPolyRegFun N P) = mvPolyRegFun N (MvPolynomial.X i * P) := by
  apply RegFun.ext_mem; intro x hx
  rw [coordOp_apply, mvPolyRegFun_apply_of_mem _ hx, mvPolyRegFun_apply_of_mem _ hx, map_mul,
    MvPolynomial.eval_X]
theorem permOp_mvPolyRegFun {N : ℕ} (σ : Equiv.Perm (Fin N)) (P : MvPolynomial (Fin N) ℂ) :
    permOp σ (mvPolyRegFun N P) = mvPolyRegFun N (MvPolynomial.rename σ P) := by
  apply RegFun.ext_mem; intro x hx
  rw [permOp_apply, mvPolyRegFun_apply_of_mem _ (mem_regDomain_permVec hx σ⁻¹),
    mvPolyRegFun_apply_of_mem _ hx, MvPolynomial.eval_rename]
  exact congrArg (fun φ ↦ MvPolynomial.eval φ P) (funext fun k ↦ by simp [permVec_apply]; rfl)
theorem swapOp_mvPolyRegFun {N : ℕ} (i j : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    swapOp i j (mvPolyRegFun N P) = mvPolyRegFun N (MvPolynomial.swapVar i j P) := by
  rw [swapOp_def, permOp_mvPolyRegFun, MvPolynomial.swapVar_apply]
theorem pderivOp_mvPolyRegFun {N : ℕ} (i : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    pderivOp i (mvPolyRegFun N P) = mvPolyRegFun N (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.pderiv_C, mvPolyRegFun_zero, MvPolynomial.C_eq_smul_one,
      mvPolyRegFun_smul, mvPolyRegFun_one, map_smul, pderivOp_one, smul_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    have hc := congrArg (fun A : Op N ↦ A (mvPolyRegFun N p)) (pderivOp_coordOp i k)
    rw [commOp_apply, sub_eq_iff_eq_add] at hc
    rw [MvPolynomial.pderiv_mul, mul_comm, ← coordOp_mvPolyRegFun, hc, hp, coordOp_mvPolyRegFun,
      mul_comm (MvPolynomial.pderiv i p) (MvPolynomial.X k), mvPolyRegFun_add]
    by_cases hik : i = k
    · subst hik; simp [add_comm]
    · simp [hik, MvPolynomial.pderiv_X_of_ne (Ne.symm hik)]
/-- Intertwining between `\nabla'_i` on `RegFun N` and `MvPolynomial.dunklOp`. -/
theorem dunklPrimeOp_mvPolyRegFun {N : ℕ} (g : ℝ) (i : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    dunklPrimeOp g i (mvPolyRegFun N P) =
      mvPolyRegFun N (MvPolynomial.dunklOp N (g : ℂ) i P) := by
  rw [dunklPrimeOp_def, MvPolynomial.dunklOp_def, mvPolyRegFun_add, mvPolyRegFun_smul,
    mvPolyRegFun_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    pderivOp_mvPolyRegFun]; congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinv := congrArg (invDiffOp i j) (by
    rw [LinearMap.sub_apply, coordOp_mvPolyRegFun, coordOp_mvPolyRegFun, ← mvPolyRegFun_sub,
      ← sub_mul, MvPolynomial.mul_divDiff, mvPolyRegFun_sub, LinearMap.sub_apply,
      one_apply_eq_self, swapOp_mvPolyRegFun] : (coordOp i - coordOp j)
      (mvPolyRegFun N (MvPolynomial.divDiff i j P)) = (1 - swapOp i j) (mvPolyRegFun N P))
  rw [← mul_apply_eq_comp, invDiffOp_mul_coordDiff (Finset.mem_erase.mp hj).1.symm,
    one_apply_eq_self, ← mul_apply_eq_comp] at hinv; exact hinv.symm
theorem eulerOp_mvPolyRegFun_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous d) : eulerOp N (mvPolyRegFun N P) = (d : ℂ) • mvPolyRegFun N P := by
  rw [eulerOp_def, LinearMap.sum_apply]; simp_rw [mul_apply_eq_comp, pderivOp_mvPolyRegFun,
    coordOp_mvPolyRegFun, ← mvPolyRegFun_sum, hP.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℂ,
    mvPolyRegFun_smul]
theorem radPowFun_two_eq_mvPolyRegFun (N : ℕ) :
    radPowFun N 2 = mvPolyRegFun N (∑ i : Fin N, MvPolynomial.X i ^ 2) := by
  apply RegFun.ext_mem; intro x hx
  rw [radPowFun_apply_of_mem 2 hx, mvPolyRegFun_apply_of_mem _ hx, map_sum,
    show ((‖x‖ ^ (2 : ℝ) : ℝ) : ℂ) = ((∑ i : Fin N, x i * x i : ℝ) : ℂ) by
      rw [Real.rpow_two, EuclideanSpace.norm_sq_eq]; simp [sq, Real.norm_eq_abs, abs_mul_abs_self],
    Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-! ### Deformed Spherical Harmonics `h_m` and `h^{\mathrm{sym}}_k` -/

theorem eulerOp_radPowFun (N : ℕ) (α : ℝ) :
    eulerOp N (radPowFun N α) = (α : ℂ) • radPowFun N α := by
  have hc := congrArg (fun A : Op N ↦ A 1) (commOp_eulerOp_radPowOp N α)
  rwa [commOp_apply, eulerOp_one, map_zero, sub_zero, LinearMap.smul_apply,
    radPowOp_apply_eq_mul, mul_one] at hc
theorem dunklPrimeOp_radPowFun_mul {N : ℕ} (g : ℝ) (i : Fin N) (α : ℝ) (f : RegFun N) :
    dunklPrimeOp g i (radPowFun N α * f) =
      (α : ℂ) • coordOp i (radPowFun N (α - 2) * f) + radPowFun N α * dunklPrimeOp g i f := by
  have hc := congrArg (fun A : Op N ↦ A f) (commOp_dunklPrimeOp_radPowOp g i α)
  rw [commOp_apply, LinearMap.smul_apply, mul_apply_eq_comp, sub_eq_iff_eq_add] at hc
  simpa only [radPowOp_apply_eq_mul] using hc
/-- Ordered product `\nabla'_1{}^{m_1}\cdots \nabla'_N{}^{m_N}` (`\eqref{hn}`). -/
noncomputable def dunklPrimeWordOp {N : ℕ} (g : ℝ) (m : Fin N → ℕ) : Op N :=
  ((List.finRange N).map fun i ↦ dunklPrimeOp g i ^ m i).prod
theorem dunklPrimeWordOp_def {N : ℕ} (g : ℝ) (m : Fin N → ℕ) :
    dunklPrimeWordOp g m = ((List.finRange N).map fun i ↦ dunklPrimeOp g i ^ m i).prod := by
  rw [dunklPrimeWordOp]
/-- Deformed homogeneous harmonic polynomial `h_{m_1\dots m_N}(x)` (`\eqref{hn}`). -/
noncomputable def deformedHarmonicFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) : RegFun N :=
  radPowFun N (2 * (calogeroCoupling N g - 1 + ((∑ i : Fin N, m i : ℕ) : ℝ)) + (N : ℝ)) *
    dunklPrimeWordOp g m (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ)))
theorem deformedHarmonicFun_def (N : ℕ) (g : ℝ) (m : Fin N → ℕ) : deformedHarmonicFun N g m =
    radPowFun N (2 * (calogeroCoupling N g - 1 + ((∑ i : Fin N, m i : ℕ) : ℝ)) + (N : ℝ)) *
      dunklPrimeWordOp g m (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ))) := by
  rw [deformedHarmonicFun]
/-- Orbital quantum number `l = k_1 + \sum_{i=3}^N i k_i` (`\eqref{lsym}`). -/
def symOrbitalDeg {N : ℕ} (k : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, if i.val = 1 then 0 else (i.val + 1) * k i
theorem symOrbitalDeg_def {N : ℕ} (k : Fin N → ℕ) :
    symOrbitalDeg k = ∑ i : Fin N, if i.val = 1 then 0 else (i.val + 1) * k i := by
  rw [symOrbitalDeg]
theorem symOrbitalDeg_eq_sum_filter {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) : symOrbitalDeg k =
    k ⟨0, hN⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 2 ≤ i.val), (i.val + 1) * k i := by
  rw [symOrbitalDeg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
  simp only [Nat.zero_ne_add_one, ite_false, zero_add, one_mul]; congr 1
  rw [show Finset.univ.filter (fun i : Fin N ↦ 2 ≤ i.val) = (Finset.univ.erase
      (⟨0, hN⟩ : Fin N)).filter (fun i : Fin N ↦ i.val ≠ 1) by ext ⟨v, hv⟩; simp; omega,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.val = 1 <;> simp [hi]
/-- Symmetrized operator `\mathcal{D}_1^{k_1}\mathcal{D}_3^{k_3}\cdots \mathcal{D}_N^{k_N}`
(`\eqref{hk}`). -/
noncomputable def symDunklPrimeWordOp {N : ℕ} (g : ℝ) (k : Fin N → ℕ) : Op N :=
  ((List.finRange N).map fun i ↦
    if i.val = 1 then (1 : Op N) else powerSumDunklPrime N g (i.val + 1) ^ k i).prod
theorem symDunklPrimeWordOp_def {N : ℕ} (g : ℝ) (k : Fin N → ℕ) : symDunklPrimeWordOp g k =
    ((List.finRange N).map fun i ↦
      if i.val = 1 then (1 : Op N) else powerSumDunklPrime N g (i.val + 1) ^ k i).prod := by
  rw [symDunklPrimeWordOp]
/-- Symmetrized deformed harmonic polynomial `h^{\mathrm{sym}}_{k_1 k_3\dots k_N}(x)`
(`\eqref{hk}`). -/
noncomputable def symDeformedHarmonicFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) : RegFun N :=
  radPowFun N (2 * (calogeroCoupling N g - 1 + (symOrbitalDeg k : ℝ)) + (N : ℝ)) *
    symDunklPrimeWordOp g k (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ)))
theorem symDeformedHarmonicFun_def (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    symDeformedHarmonicFun N g k =
      radPowFun N (2 * (calogeroCoupling N g - 1 + (symOrbitalDeg k : ℝ)) + (N : ℝ)) *
        symDunklPrimeWordOp g k (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ))) := by
  rw [symDeformedHarmonicFun]

private noncomputable def polyStepOp (N : ℕ) (g α : ℝ) (i : Fin N)
    (P : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  (α : ℂ) • (MvPolynomial.X i * P) +
    (∑ k : Fin N, MvPolynomial.X k ^ 2) * MvPolynomial.dunklOp N (g : ℂ) i P
private lemma radPowFun_add_mul {N : ℕ} (a b : ℝ) (f : RegFun N) :
    radPowFun N a * (radPowFun N b * f) = radPowFun N (a + b) * f := by
  apply RegFun.ext_mem; intro x hx
  simp only [RegFun.extend_mul, radPowFun_apply_of_mem _ hx, ← mul_assoc,
    ← Complex.ofReal_mul, Real.rpow_add (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1)]
private lemma dunklPrimeOp_radPowFun_mvPolyRegFun {N : ℕ} (g α : ℝ) (i : Fin N)
    (P : MvPolynomial (Fin N) ℂ) : dunklPrimeOp g i (radPowFun N α * mvPolyRegFun N P) =
      radPowFun N (α - 2) * mvPolyRegFun N (polyStepOp N g α i P) := by
  rw [dunklPrimeOp_radPowFun_mul, dunklPrimeOp_mvPolyRegFun, polyStepOp, mvPolyRegFun_add,
    mvPolyRegFun_smul, mvPolyRegFun_mul (N := N) (∑ k : Fin N, MvPolynomial.X k ^ 2),
    ← radPowFun_two_eq_mvPolyRegFun, show coordOp i (radPowFun N (α - 2) * mvPolyRegFun N P) =
      radPowFun N (α - 2) * mvPolyRegFun N (MvPolynomial.X i * P) by
      rw [← coordOp_mvPolyRegFun]; apply RegFun.ext_mem; intro x _; simp; ring,
    show radPowFun N α * mvPolyRegFun N (MvPolynomial.dunklOp N (g : ℂ) i P) = radPowFun N
      (α - 2) * (radPowFun N 2 * mvPolyRegFun N (MvPolynomial.dunklOp N (g : ℂ) i P)) by
      rw [radPowFun_add_mul, show α - 2 + 2 = α by ring], ← mul_smul_comm, mul_add]
private lemma isHomogeneous_polyStepOp {N d : ℕ} (g α : ℝ) (i : Fin N)
    {P : MvPolynomial (Fin N) ℂ} (hP : P.IsHomogeneous d) :
    (polyStepOp N g α i P).IsHomogeneous (d + 1) := by
  refine MvPolynomial.IsHomogeneous.add (by rw [MvPolynomial.smul_eq_C_mul]; simpa [add_comm]
    using ((MvPolynomial.isHomogeneous_X ℂ i).mul hP).C_mul (α : ℂ)) ?_
  cases d with
  | zero => rw [hP.dunklOp_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ ℂ _
  | succ d =>
    rw [show d + 1 + 1 = 2 + (d + 1 - 1) by omega]
    exact (MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun k _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_X ℂ k).pow 2).mul hP.dunklOp_pred
private noncomputable def polyPowStepOp (N : ℕ) (g α : ℝ) (i : Fin N) :
    ℕ → MvPolynomial (Fin N) ℂ → MvPolynomial (Fin N) ℂ
  | 0, P => P
  | q + 1, P => polyStepOp N g (α - 2 * (q : ℝ)) i (polyPowStepOp N g α i q P)
private lemma polyPowStepOp_spec {N d : ℕ} (g α : ℝ) (i : Fin N) (q : ℕ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P.IsHomogeneous d) :
    (polyPowStepOp N g α i q P).IsHomogeneous (d + q) ∧
    (dunklPrimeOp g i ^ q) (radPowFun N α * mvPolyRegFun N P) =
      radPowFun N (α - 2 * (q : ℝ)) * mvPolyRegFun N (polyPowStepOp N g α i q P) ∧
    (∀ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ (polyPowStepOp N g α i q P) =
      polyPowStepOp N g α (σ i) q (MvPolynomial.rename σ P)) := by
  induction q with
  | zero => exact ⟨by simpa [polyPowStepOp] using hP, by simp [polyPowStepOp], fun _ ↦ rfl⟩
  | succ q ih =>
    refine ⟨by rw [polyPowStepOp, ← add_assoc]; exact isHomogeneous_polyStepOp _ _ i ih.1,
      by rw [pow_succ', mul_apply_eq_comp, ih.2.1, dunklPrimeOp_radPowFun_mvPolyRegFun,
        polyPowStepOp]; congr 2; push_cast; ring, fun σ ↦ ?_⟩
    have hsum : MvPolynomial.rename σ (∑ k : Fin N, (MvPolynomial.X k :
        MvPolynomial (Fin N) ℂ) ^ 2) = ∑ k : Fin N, MvPolynomial.X k ^ 2 := by
      simpa [map_sum] using Finset.sum_equiv σ (by simp) fun k _ ↦ by simp
    rw [polyPowStepOp, polyStepOp, polyPowStepOp, polyStepOp, map_add, map_smul, map_mul,
      MvPolynomial.rename_X, map_mul, hsum, MvPolynomial.rename_dunklOp, ih.2.2 σ]
private lemma poly_listProd_invariant {N : ℕ} (Inv : MvPolynomial (Fin N) ℂ → Prop)
    (op : Fin N → Op N) (deg : Fin N → ℕ)
    (hstep : ∀ (i : Fin N) (α : ℝ) (d : ℕ) (P : MvPolynomial (Fin N) ℂ), P.IsHomogeneous d →
      Inv P → ∃ Q : MvPolynomial (Fin N) ℂ, Q.IsHomogeneous (d + deg i) ∧ Inv Q ∧
        op i (radPowFun N α * mvPolyRegFun N P) =
          radPowFun N (α - 2 * (deg i : ℝ)) * mvPolyRegFun N Q)
    (L : List (Fin N)) (α : ℝ) (d : ℕ) (P : MvPolynomial (Fin N) ℂ)
    (hP : P.IsHomogeneous d) (hInv : Inv P) : ∃ Q : MvPolynomial (Fin N) ℂ,
      Q.IsHomogeneous (d + (L.map deg).sum) ∧ Inv Q ∧ (L.map op).prod
        (radPowFun N α * mvPolyRegFun N P) =
          radPowFun N (α - 2 * ((L.map deg).sum : ℝ)) * mvPolyRegFun N Q := by
  induction L with
  | nil => exact ⟨P, by simpa using hP, hInv, by simp⟩
  | cons i L ih =>
    obtain ⟨Q₁, h1, h2, h3⟩ := ih; obtain ⟨Q₂, h4, h5, h6⟩ := hstep i _ _ Q₁ h1 h2
    exact ⟨Q₂, by rw [List.map_cons, List.sum_cons, add_left_comm, add_comm (deg i)]; exact h4, h5,
      by rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, h3, h6, List.map_cons,
        List.sum_cons]; congr 2; push_cast; ring⟩
private lemma radPowFun_add_cancel_mul {N : ℕ} (a b : ℝ) (f : RegFun N) (h : a + b = 0) :
    radPowFun N a * (radPowFun N b * f) = f := by
  rw [radPowFun_add_mul, h]; apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_mul, radPowFun_apply_of_mem 0 hx, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Polynomiality of `deformedHarmonicFun`: `h_{m_1\dots m_N}` is homogeneous of degree `l`. -/
theorem deformedHarmonicFun_eq_mvPolyRegFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    ∃ P : MvPolynomial (Fin N) ℂ,
      P.IsHomogeneous (∑ i : Fin N, m i) ∧ deformedHarmonicFun N g m = mvPolyRegFun N P := by
  let α₀ : ℝ := -2 * (calogeroCoupling N g - 1) - (N : ℝ)
  obtain ⟨P, h1, _, h2⟩ := poly_listProd_invariant (fun _ ↦ True) (fun i ↦ dunklPrimeOp g i ^ m i)
    m (fun i α d P hP _ ↦ ⟨_, (polyPowStepOp_spec g α i (m i) hP).1, trivial,
      (polyPowStepOp_spec g α i (m i) hP).2.1⟩) (List.finRange N) α₀ 0 1
    (MvPolynomial.isHomogeneous_one (Fin N) ℂ) trivial
  rw [zero_add, (Fin.sum_univ_def m).symm] at h1
  rw [(Fin.sum_univ_def m).symm, mvPolyRegFun_one, mul_one] at h2
  exact ⟨P, h1, by rw [deformedHarmonicFun_def, dunklPrimeWordOp_def, h2,
    radPowFun_add_cancel_mul _ _ _ (by dsimp [α₀]; ring)]⟩

/-- Symmetry of `symDeformedHarmonicFun` under all particle permutations. -/
theorem symDeformedHarmonicFun_isSymmetric (N : ℕ) (g : ℝ) (k : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    permOp σ (symDeformedHarmonicFun N g k) = symDeformedHarmonicFun N g k := by
  have hrad (α : ℝ) : permOp σ (radPowFun N α) = radPowFun N α := by
    apply RegFun.ext_mem; intro x hx
    rw [permOp_apply, radPowFun_apply_of_mem α (mem_regDomain_permVec hx σ⁻¹),
      radPowFun_apply_of_mem α hx, norm_permVec]
  have hword : permOp σ * symDunklPrimeWordOp g k = symDunklPrimeWordOp g k * permOp σ := by
    rw [symDunklPrimeWordOp_def, ← commOp_eq_zero_iff]
    refine commOp_listProd_right_of_zero fun B hB ↦ ?_
    rcases List.mem_map.mp hB with ⟨i, _, rfl⟩; split_ifs
    · simp
    · exact commOp_pow_right_of_zero (commOp_eq_zero_iff.mpr (permOp_powerSumDunklPrime σ g _)) _
  rw [symDeformedHarmonicFun_def, permOp_mul_reg, hrad, ← mul_apply_eq_comp, hword,
    mul_apply_eq_comp, hrad]

private def symDegAt {N : ℕ} (k : Fin N → ℕ) (i : Fin N) : ℕ :=
  if i.val = 1 then 0 else (i.val + 1) * k i
private noncomputable def symOpAt {N : ℕ} (g : ℝ) (k : Fin N → ℕ) (i : Fin N) : Op N :=
  if i.val = 1 then (1 : Op N) else powerSumDunklPrime N g (i.val + 1) ^ k i

/-- `symDeformedHarmonicFun` is a symmetric homogeneous polynomial of degree `symOrbitalDeg k`. -/
theorem symDeformedHarmonicFun_eq_mvPolyRegFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    ∃ P : MvPolynomial (Fin N) ℂ, P.IsHomogeneous (symOrbitalDeg k) ∧ P.IsSymmetric ∧
      symDeformedHarmonicFun N g k = mvPolyRegFun N P := by
  let α₀ : ℝ := -2 * (calogeroCoupling N g - 1) - (N : ℝ)
  have hpowSum (q m : ℕ) : ∀ (α : ℝ) (d : ℕ) (P : MvPolynomial (Fin N) ℂ), P.IsHomogeneous d →
      P.IsSymmetric → ∃ Q : MvPolynomial (Fin N) ℂ, Q.IsHomogeneous (d + q * m) ∧ Q.IsSymmetric ∧
        (powerSumDunklPrime N g q ^ m) (radPowFun N α * mvPolyRegFun N P) =
          radPowFun N (α - 2 * ((q * m : ℕ) : ℝ)) * mvPolyRegFun N Q := by
    induction m with
    | zero => intro α d P hP hs; exact ⟨P, by simpa using hP, hs, by simp⟩
    | succ m ih =>
      intro α d P hP hs; obtain ⟨Q₁, h1, h2, h3⟩ := ih α d P hP hs
      have hS (i : Fin N) := polyPowStepOp_spec g (α - 2 * ((q * m : ℕ) : ℝ)) i q h1
      refine ⟨∑ i : Fin N, polyPowStepOp N g _ i q Q₁, by
          rw [Nat.mul_succ, ← add_assoc]
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ (hS i).1, fun σ ↦ by
          rw [map_sum]; exact Finset.sum_equiv σ (by simp) fun i _ ↦ by
            rw [(hS i).2.2 σ, h2 σ], ?_⟩
      rw [pow_succ', mul_apply_eq_comp, h3]
      simp only [powerSumDunklPrime_def, LinearMap.sum_apply, mvPolyRegFun_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [(hS i).2.1]; congr 2; push_cast [Nat.mul_succ]; ring
  obtain ⟨P, h1, h2, h3⟩ := poly_listProd_invariant MvPolynomial.IsSymmetric (symOpAt g k)
    (symDegAt k) (fun i α d P hP hs ↦ by
      by_cases hi : i.val = 1
      · exact ⟨P, by simpa [symDegAt, hi] using hP, hs, by simp [symOpAt, symDegAt, hi]⟩
      · obtain ⟨Q, hQ⟩ := hpowSum (i.val + 1) (k i) α d P hP hs
        exact ⟨Q, by simpa [symDegAt, hi] using hQ.1, hQ.2.1,
          by simpa [symOpAt, symDegAt, hi] using hQ.2.2⟩)
    (List.finRange N) α₀ 0 1 (MvPolynomial.isHomogeneous_one (Fin N) ℂ) (fun σ ↦ by simp)
  have hsl : ((List.finRange N).map (symDegAt k)).sum = symOrbitalDeg k :=
    (Fin.sum_univ_def (symDegAt k)).symm.trans (symOrbitalDeg_def k).symm
  rw [zero_add, hsl] at h1; rw [hsl, mvPolyRegFun_one, mul_one] at h3
  have hrad := radPowFun_add_cancel_mul (N := N)
    (2 * (calogeroCoupling N g - 1 + (symOrbitalDeg k : ℝ)) + (N : ℝ))
    (α₀ - 2 * (symOrbitalDeg k : ℝ)) (mvPolyRegFun N P) (by dsimp [α₀]; ring)
  exact ⟨P, h1, h2, by
    rw [symDeformedHarmonicFun_def, symDunklPrimeWordOp_def]
    rw [show ((List.finRange N).map fun i ↦
        if i.val = 1 then (1 : Op N) else powerSumDunklPrime N g (i.val + 1) ^ k i).prod =
        ((List.finRange N).map (symOpAt g k)).prod from rfl, h3, hrad]⟩

/-- Linear dependence `\sum_{i=1}^N h_{m_1\dots (m_i+2)\dots m_N} = 0` (`\eqref{dep}`). -/
theorem deformedHarmonicFun_linear_dependence (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    ∑ i : Fin N, deformedHarmonicFun N g (Function.update m i (m i + 2)) = 0 := by
  have hword : ∀ (L : List (Fin N)) (i : Fin N), L.Nodup → i ∈ L →
      (L.map fun j ↦ dunklPrimeOp g j ^ Function.update m i (m i + 2) j).prod =
        (L.map fun j ↦ dunklPrimeOp g j ^ m j).prod * dunklPrimeOp g i ^ 2 := by
    intro L i hnd hiL; induction L with
    | nil => simp at hiL
    | cons a L ih =>
      rw [List.nodup_cons] at hnd; rcases List.mem_cons.mp hiL with rfl | hiL'
      · have hc : dunklPrimeOp g i ^ 2 * (L.map fun j ↦ dunklPrimeOp g j ^ m j).prod =
            (L.map fun j ↦ dunklPrimeOp g j ^ m j).prod * dunklPrimeOp g i ^ 2 :=
          commOp_eq_zero_iff.mp <| commOp_listProd_right_of_zero fun B hB ↦ by
            rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
            exact commOp_pow_of_zero (commOp_dunklPrimeOp g i j) 2 (m j)
        rw [List.map_cons, List.prod_cons, Function.update_self, List.map_congr_left fun j hj ↦
            by rw [Function.update_of_ne (fun (h : j = i) ↦ hnd.1 (h ▸ hj))],
          pow_add, mul_assoc, hc, ← mul_assoc, List.map_cons, List.prod_cons]
      · rw [List.map_cons, List.prod_cons, Function.update_of_ne (fun (h : a = i) ↦
            hnd.1 (h ▸ hiL')), ih hnd.2 hiL', ← mul_assoc, List.map_cons, List.prod_cons]
  have hterm (i : Fin N) : deformedHarmonicFun N g (Function.update m i (m i + 2)) =
      radPowFun N (2 * (calogeroCoupling N g - 1 + (((∑ j : Fin N, m j) + 2 : ℕ) : ℝ)) +
        (N : ℝ)) * (dunklPrimeWordOp g m * (dunklPrimeOp g i ^ 2))
        (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ))) := by
    rw [deformedHarmonicFun_def, (show (∑ j : Fin N, Function.update m i (m i + 2) j) =
      (∑ j : Fin N, m j) + 2 by simp [show (fun j ↦ Function.update m i (m i + 2) j) =
        fun j ↦ m j + if j = i then 2 else 0 from funext fun j ↦ by
        by_cases h : j = i <;> simp [h], Finset.sum_add_distrib]), dunklPrimeWordOp_def,
      hword (List.finRange N) i (List.nodup_finRange N) (List.mem_finRange i),
      ← dunklPrimeWordOp_def]
  simp_rw [hterm, ← Finset.mul_sum, ← LinearMap.sum_apply, ← Finset.mul_sum,
    ← powerSumDunklPrime_def, ← dunklPrimeLaplacian_def, mul_apply_eq_comp,
    dunklPrimeLaplacian_baseRadPow_eq_zero, map_zero, mul_zero]

private lemma commOp_eulerOp_pow {N : ℕ} {A : Op N} {c : ℂ} (h : commOp (eulerOp N) A = c • A)
    (k : ℕ) : commOp (eulerOp N) (A ^ k) = ((k : ℂ) * c) • (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', commOp_mul_right, ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ', ← add_smul]
    congr 1; push_cast; ring
private lemma commOp_eulerOp_dunklPrimeOp_pow {N : ℕ} (g : ℝ) (i : Fin N) (k : ℕ) :
    commOp (eulerOp N) (dunklPrimeOp g i ^ k) = (-(k : ℂ)) • (dunklPrimeOp g i ^ k) := by
  simpa using commOp_eulerOp_pow (show commOp (eulerOp N) (dunklPrimeOp g i) =
    (-1 : ℂ) • dunklPrimeOp g i by rw [commOp_eulerOp_dunklPrimeOp, neg_one_smul]) k
private lemma momSqOp_calogeroJastrow_mul_word {N : ℕ} (g : ℝ) (l : ℕ) (L : List (Op N × ℕ))
    (hL_lap : ∀ p ∈ L, commOp (dunklPrimeLaplacian N g) p.1 = 0)
    (hL_eul : ∀ p ∈ L, commOp (eulerOp N) p.1 = (-(p.2 : ℂ)) • p.1)
    (hsum : (L.map Prod.snd).sum = l) : momSqOp N g (calogeroJastrowFun N g * (radPowFun N
      (2 * (calogeroCoupling N g - 1 + (l : ℝ)) + (N : ℝ)) * (L.map Prod.fst).prod
      (radPowFun N (-2 * (calogeroCoupling N g - 1) - (N : ℝ))))) = 0 := by
  let α₀ : ℝ := -2 * (calogeroCoupling N g - 1) - (N : ℝ)
  have hw_lap : dunklPrimeLaplacian N g ((L.map Prod.fst).prod (radPowFun N α₀)) = 0 := by
    rw [← mul_apply_eq_comp, commOp_eq_zero_iff.mp (commOp_listProd_right_of_zero fun B hB ↦ by
      rcases List.mem_map.mp hB with ⟨p, hp, rfl⟩; exact hL_lap p hp),
      mul_apply_eq_comp, dunklPrimeLaplacian_baseRadPow_eq_zero, map_zero]
  have hcomm_eul : commOp (eulerOp N) (L.map Prod.fst).prod =
      (-((L.map Prod.snd).sum : ℂ)) • (L.map Prod.fst).prod := by
    clear hw_lap hL_lap hsum; induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.prod_cons, commOp_mul_right, hL_eul p (by simp), ih (fun q hq ↦
        hL_eul q (by simp [hq])), smul_mul_assoc, mul_smul_comm, ← add_smul, List.map_cons,
        List.sum_cons]; congr 1; push_cast; ring
  have hw_eul : eulerOp N ((L.map Prod.fst).prod (radPowFun N α₀)) =
      ((α₀ - (l : ℝ) : ℝ) : ℂ) • (L.map Prod.fst).prod (radPowFun N α₀) := by
    have hc := congrArg (fun A : Op N ↦ A (radPowFun N α₀)) hcomm_eul
    rw [commOp_apply, sub_eq_iff_eq_add] at hc
    rw [hc, eulerOp_radPowFun, map_smul, LinearMap.smul_apply, hsum, ← add_smul]; congr 1
    push_cast; ring
  rw [momSqOp_calogeroJastrow_mul, dunklPrimeLaplacian_radPowFun_mul, hw_lap, mul_zero, zero_add,
    hw_eul, mul_smul_comm, smul_smul, ← add_smul, show (((2 * (calogeroCoupling N g - 1 +
      (l : ℝ)) + (N : ℝ)) * (2 * calogeroCoupling N g + (N : ℝ) + (2 * (calogeroCoupling N g - 1
      + (l : ℝ)) + (N : ℝ)) - 2) : ℝ) : ℂ) + 2 * ((2 * (calogeroCoupling N g - 1 + (l : ℝ)) +
      (N : ℝ) : ℝ) : ℂ) * ((α₀ - (l : ℝ) : ℝ) : ℂ) = 0 by dsimp [α₀]; push_cast; ring,
    zero_smul, mul_zero, neg_zero]

/-- Dunkl harmonicity `\pi^2 (\phi h_{m_1\dots m_N}) = 0` (`dynCoul-archiv-final.tex:1024`). -/
theorem momSqOp_calogeroJastrow_mul_deformedHarmonicFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    momSqOp N g (calogeroJastrowFun N g * deformedHarmonicFun N g m) = 0 := by
  let L : List (Op N × ℕ) := (List.finRange N).map fun i ↦ (dunklPrimeOp g i ^ m i, m i)
  rw [deformedHarmonicFun_def, show dunklPrimeWordOp g m = (L.map Prod.fst).prod by
    rw [dunklPrimeWordOp_def, List.map_map]; rfl]
  refine momSqOp_calogeroJastrow_mul_word g (∑ i : Fin N, m i) L (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (by rw [List.map_map]; exact (Fin.sum_univ_def m).symm)
  · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact commOp_pow_right_of_zero (commOp_powerSumDunklPrime_dunklPrimeOp g 2 i) _
  · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact commOp_eulerOp_dunklPrimeOp_pow g i (m i)

/-- Dunkl harmonicity `\pi^2 (\phi h^{\mathrm{sym}}_{k_1 k_3\dots k_N}) = 0`
(`dynCoul-archiv-final.tex:1142`). -/
theorem momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    momSqOp N g (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) = 0 := by
  have hcomm_D (q : ℕ) : commOp (eulerOp N) (powerSumDunklPrime N g q) =
      (-(q : ℂ)) • powerSumDunklPrime N g q := by
    rw [powerSumDunklPrime_def, commOp_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← commOp_def]; exact commOp_eulerOp_dunklPrimeOp_pow g i q
  let L : List (Op N × ℕ) := (List.finRange N).map fun i ↦ (symOpAt g k i, symDegAt k i)
  rw [symDeformedHarmonicFun_def, show symDunklPrimeWordOp g k = (L.map Prod.fst).prod by
    rw [symDunklPrimeWordOp_def, List.map_map]; rfl]
  refine momSqOp_calogeroJastrow_mul_word g (symOrbitalDeg k) L (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (by rw [symOrbitalDeg_def, List.map_map]; exact (Fin.sum_univ_def (symDegAt k)).symm)
  · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; dsimp [symOpAt]; split_ifs
    · simp
    · exact commOp_pow_right_of_zero (commOp_powerSumDunklPrime N g 2 (i.val + 1)) _
  · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; dsimp [symOpAt, symDegAt]; by_cases hi : i.val = 1
    · simp [hi]
    · simp only [hi, ite_false]; rw [commOp_eulerOp_pow (hcomm_D (i.val + 1)) (k i)]; congr 1
      push_cast; ring

/-- Euler homogeneity `(r\partial_r) h_m = l h_m`. -/
theorem eulerOp_deformedHarmonicFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    eulerOp N (deformedHarmonicFun N g m) =
      ((∑ i : Fin N, m i : ℕ) : ℂ) • deformedHarmonicFun N g m := by
  obtain ⟨P, h1, h2⟩ := deformedHarmonicFun_eq_mvPolyRegFun N g m
  rw [h2, eulerOp_mvPolyRegFun_of_isHomogeneous h1]
/-- Euler homogeneity `(r\partial_r) h^{\mathrm{sym}}_k = l h^{\mathrm{sym}}_k`. -/
theorem eulerOp_symDeformedHarmonicFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    eulerOp N (symDeformedHarmonicFun N g k) =
      (symOrbitalDeg k : ℂ) • symDeformedHarmonicFun N g k := by
  obtain ⟨P, h1, _, h2⟩ := symDeformedHarmonicFun_eq_mvPolyRegFun N g k
  rw [h2, eulerOp_mvPolyRegFun_of_isHomogeneous h1]
/-- Total Euler homogeneity `(r\partial_r)(\phi h_m) = (c_g + l)\phi h_m`
(`dynCoul-archiv-final.tex:1076`). -/
theorem eulerOp_calogeroJastrow_mul_deformedHarmonicFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    eulerOp N (calogeroJastrowFun N g * deformedHarmonicFun N g m) =
      ((calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ) : ℝ) : ℂ) •
        (calogeroJastrowFun N g * deformedHarmonicFun N g m) := by
  rw [eulerOp_calogeroJastrow_mul, eulerOp_deformedHarmonicFun, mul_smul_comm, ← add_smul]
  congr 1; push_cast; ring
/-- Total Euler homogeneity `(r\partial_r)(\phi h^{\mathrm{sym}}_k) = (c_g + l)\phi
h^{\mathrm{sym}}_k` (`dynCoul-archiv-final.tex:1152`). -/
theorem eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    eulerOp N (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) =
      ((calogeroCoupling N g + (symOrbitalDeg k : ℝ) : ℝ) : ℂ) •
        (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) := by
  rw [eulerOp_calogeroJastrow_mul, eulerOp_symDeformedHarmonicFun, mul_smul_comm, ← add_smul]
  congr 1; push_cast; ring

end
end Papers.arxiv_2603_21325
