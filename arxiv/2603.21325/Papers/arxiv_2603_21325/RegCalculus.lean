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

public import Papers.arxiv_2603_21325.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular-Domain Calculus and Operator API

`SmoothMap`-backed calculus, coordinate-permutation, multiplication, and differential-commutator
API for `RegFun` and `Op` on the punctured regular configuration space `regDomain N`.
-/

namespace Papers.arxiv_2603_21325

public section

open scoped ContDiff RealInnerProductSpace Topology

/-! ### Domain, basis, and permutation vector lemmas -/

theorem uniqueDiffOn_regDomain (N : ℕ) : UniqueDiffOn ℝ (regDomain N) :=
  (isOpen_regDomain N).uniqueDiffOn

theorem mem_regDomain_smul {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N)
    {c : ℝ} (hc : c ≠ 0) : c • x ∈ regDomain N := by
  rw [mem_regDomain_iff] at hx ⊢
  refine ⟨smul_ne_zero hc hx.1, fun i j hij ↦ ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, ne_eq, mul_eq_mul_left_iff, not_or]
  exact ⟨hx.2 i j hij, hc⟩

theorem nonempty_regDomain {N : ℕ} (hN : 1 ≤ N) : (regDomain N).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin N ↦ (i : ℝ) + 1), ?_⟩
  rw [mem_regDomain_iff]
  refine ⟨fun h0 ↦ ?_, fun i j hij heq ↦ ?_⟩
  · have h0' : (((⟨0, hN⟩ : Fin N) : ℝ) + 1) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h0
    linarith
  · have : (i : ℝ) = (j : ℝ) := by linarith
    exact hij (Fin.ext (Nat.cast_injective this))

theorem mem_regDomain_swapVec {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N)
    (i j : Fin N) : swapVec i j x ∈ regDomain N := by
  rw [swapVec_def]; exact mem_regDomain_permVec hx (Equiv.swap i j)

/-- Coordinate basis vector `e_i` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def basisVec {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single i 1

theorem basisVec_def {N : ℕ} (i : Fin N) : basisVec i = EuclideanSpace.single i (1 : ℝ) := by
  rw [basisVec]

@[simp] theorem basisVec_apply {N : ℕ} (i j : Fin N) :
    basisVec i j = if j = i then 1 else 0 := by
  classical
  rw [basisVec_def, EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem inner_basisVec_left {N : ℕ} (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪basisVec i, x⟫ = x i := by
  rw [basisVec_def, EuclideanSpace.inner_single_left]; simp

@[simp] theorem inner_basisVec_right {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ⟪x, basisVec i⟫ = x i := by
  rw [real_inner_comm, inner_basisVec_left]

theorem norm_permVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ‖permVec σ x‖ = ‖x‖ :=
  (permVec σ).norm_map x

@[simp] theorem permVec_basisVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permVec σ (basisVec i) = basisVec (σ i) := by
  rw [permVec_def, basisVec_def, basisVec_def]; exact EuclideanSpace.piLpCongrLeft_single σ i 1

@[simp] theorem permVec_one {N : ℕ} :
    permVec (1 : Equiv.Perm (Fin N)) = LinearIsometryEquiv.refl ℝ _ := by
  ext x k; change permVec (1 : Equiv.Perm (Fin N)) x k = x k; rw [permVec_apply]; rfl

@[simp] theorem permVec_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    permVec (σ * τ) x = permVec σ (permVec τ x) := by
  ext k; simp [Equiv.Perm.mul_def]

@[simp] theorem permVec_symm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permVec σ).symm = permVec σ⁻¹ := by
  rw [permVec_def, permVec_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

@[simp] theorem swapVec_apply {N : ℕ} (i j : Fin N) (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    swapVec i j x k = x (Equiv.swap i j k) := by
  rw [swapVec_def, permVec_apply, Equiv.symm_swap]

theorem norm_swapVec {N : ℕ} (i j : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖swapVec i j x‖ = ‖x‖ := by
  rw [swapVec_def, norm_permVec]

@[simp] theorem swapVec_swapVec {N : ℕ} (i j : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    swapVec i j (swapVec i j x) = x := by ext k; simp

theorem swapVec_comm {N : ℕ} (i j : Fin N) : swapVec (N := N) i j = swapVec j i := by
  ext x k; simp [Equiv.swap_comm]

@[simp] theorem swapVec_self {N : ℕ} (i : Fin N) :
    swapVec (N := N) i i = LinearIsometryEquiv.refl ℝ _ := by ext x k; simp

@[simp] theorem swapVec_basisVec {N : ℕ} (i j k : Fin N) :
    swapVec i j (basisVec k) = basisVec (Equiv.swap i j k) := by
  rw [swapVec_def, permVec_basisVec]

/-! ### `SmoothMap`-backed `RegFun` extension API -/

theorem RegFun.ext_mem {N : ℕ} {f g : RegFun N}
    (h : ∀ x ∈ regDomain N, f.extend x = g.extend x) : f = g := by
  refine SmoothMap.ext fun x ↦ ?_
  simpa [SmoothMap.extend_apply_of_mem, x.2] using h x.1 x.2

theorem RegFun.extend_apply_of_mem {N : ℕ} (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : f.extend x = f ⟨x, hx⟩ :=
  SmoothMap.extend_apply_of_mem f hx

theorem RegFun.extend_apply_of_notMem {N : ℕ} (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ regDomain N) : f.extend x = 0 :=
  SmoothMap.extend_apply_of_notMem f hx

theorem mkRegFun_apply {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : ContDiffOn ℝ ∞ F (regDomain N)) (x : regDomainOpens N) :
    mkRegFun F hF x = F x.1 :=
  SmoothMap.ofContDiffOn_apply F hF x

theorem mkRegFun_apply_of_mem {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : ContDiffOn ℝ ∞ F (regDomain N)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (mkRegFun F hF).extend x = F x := by
  rw [SmoothMap.extend_apply_of_mem _ hx]
  exact SmoothMap.ofContDiffOn_apply F hF ⟨x, hx⟩

@[simp] theorem RegFun.extend_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (0 : RegFun N).extend x = 0 := by rw [SmoothMap.extend_zero]; rfl

theorem RegFun.extend_one_of_mem {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (1 : RegFun N).extend x = 1 := by
  rw [SmoothMap.extend_apply_of_mem _ hx]; rfl

@[simp] theorem RegFun.extend_add {N : ℕ} (f g : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (f + g).extend x = f.extend x + g.extend x := by rw [SmoothMap.extend_add]; rfl

@[simp] theorem RegFun.extend_neg {N : ℕ} (f : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (-f).extend x = -f.extend x := by rw [SmoothMap.extend_neg]; rfl

@[simp] theorem RegFun.extend_sub {N : ℕ} (f g : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (f - g).extend x = f.extend x - g.extend x := by rw [SmoothMap.extend_sub]; rfl

@[simp] theorem RegFun.extend_mul {N : ℕ} (f g : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (f * g).extend x = f.extend x * g.extend x := by
  by_cases hx : x ∈ regDomain N
  · rw [SmoothMap.extend_apply_of_mem _ hx, SmoothMap.extend_apply_of_mem _ hx,
      SmoothMap.extend_apply_of_mem _ hx]; rfl
  · rw [SmoothMap.extend_apply_of_notMem _ hx, SmoothMap.extend_apply_of_notMem _ hx, zero_mul]

@[simp] theorem RegFun.extend_smul {N : ℕ} (c : ℂ) (f : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (c • f).extend x = c * f.extend x := by rw [SmoothMap.extend_smul]; rfl

@[simp] theorem RegFun.extend_real_smul {N : ℕ} (r : ℝ) (f : RegFun N)
    (x : EuclideanSpace ℝ (Fin N)) : (r • f).extend x = (r : ℂ) * f.extend x := by
  rw [SmoothMap.extend_smul, Pi.smul_apply, Complex.real_smul]

theorem RegFun.extend_algebraMap_of_mem {N : ℕ} (c : ℂ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (algebraMap ℂ (RegFun N) c).extend x = c := by
  rw [SmoothMap.extend_apply_of_mem _ hx, SmoothMap.algebraMap_apply]

theorem RegFun.differentiableAt {N : ℕ} (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : DifferentiableAt ℝ f.extend x :=
  (f.contDiffAt_extend hx).differentiableAt (by simp)

theorem RegFun.hasFDerivAt {N : ℕ} (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : HasFDerivAt f.extend (fderiv ℝ f.extend x) x :=
  (f.differentiableAt hx).hasFDerivAt

/-! ### Commutator, anticommutator, and operator extensionality -/

@[simp] theorem commOp_apply {N : ℕ} (A B : Op N) (f : RegFun N) :
    commOp A B f = A (B f) - B (A f) := by rw [commOp_def]; rfl

@[simp] theorem anticommOp_apply {N : ℕ} (A B : Op N) (f : RegFun N) :
    anticommOp A B f = A (B f) + B (A f) := by rw [anticommOp_def]; rfl

@[simp] theorem commOp_self {N : ℕ} (A : Op N) : commOp A A = 0 := by rw [commOp_def, sub_self]

theorem commOp_antisymm {N : ℕ} (A B : Op N) : commOp A B = -commOp B A := by
  rw [commOp_def, commOp_def, neg_sub]

theorem commOp_add_left {N : ℕ} (A B C : Op N) : commOp (A + B) C = commOp A C + commOp B C := by
  simp only [commOp_def, add_mul, mul_add]; abel

theorem commOp_add_right {N : ℕ} (A B C : Op N) : commOp A (B + C) = commOp A B + commOp A C := by
  simp only [commOp_def, add_mul, mul_add]; abel

theorem commOp_sub_left {N : ℕ} (A B C : Op N) : commOp (A - B) C = commOp A C - commOp B C := by
  simp only [commOp_def, sub_mul, mul_sub]; abel

theorem commOp_sub_right {N : ℕ} (A B C : Op N) : commOp A (B - C) = commOp A B - commOp A C := by
  simp only [commOp_def, sub_mul, mul_sub]; abel

theorem commOp_neg_left {N : ℕ} (A B : Op N) : commOp (-A) B = -commOp A B := by
  simp only [commOp_def, neg_mul, mul_neg]; abel

theorem commOp_neg_right {N : ℕ} (A B : Op N) : commOp A (-B) = -commOp A B := by
  simp only [commOp_def, neg_mul, mul_neg]; abel

theorem commOp_smul_left {N : ℕ} (c : ℂ) (A B : Op N) : commOp (c • A) B = c • commOp A B := by
  simp only [commOp_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem commOp_smul_right {N : ℕ} (c : ℂ) (A B : Op N) : commOp A (c • B) = c • commOp A B := by
  simp only [commOp_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem commOp_mul_right {N : ℕ} (A B C : Op N) :
    commOp A (B * C) = commOp A B * C + B * commOp A C := by
  simp only [commOp_def, mul_assoc, sub_mul, mul_sub]; abel

theorem commOp_mul_left {N : ℕ} (A B C : Op N) :
    commOp (A * B) C = A * commOp B C + commOp A C * B := by
  simp only [commOp_def, mul_assoc, sub_mul, mul_sub]; abel

@[simp] theorem commOp_one_left {N : ℕ} (A : Op N) : commOp 1 A = 0 := by simp [commOp_def]

@[simp] theorem commOp_one_right {N : ℕ} (A : Op N) : commOp A 1 = 0 := by simp [commOp_def]

theorem commOp_eq_zero_iff {N : ℕ} {A B : Op N} : commOp A B = 0 ↔ A * B = B * A := by
  rw [commOp_def, sub_eq_zero]

theorem commOp_jacobi {N : ℕ} (A B C : Op N) :
    commOp A (commOp B C) + commOp B (commOp C A) + commOp C (commOp A B) = 0 := by
  simp only [commOp_def, mul_sub, sub_mul, mul_assoc]; abel

theorem op_ext {N : ℕ} {A B : Op N}
    (h : ∀ f : RegFun N, ∀ x ∈ regDomain N, (A f).extend x = (B f).extend x) : A = B :=
  LinearMap.ext fun f ↦ RegFun.ext_mem (h f)

theorem op_ext' {N : ℕ} {A B : Op N}
    (h : ∀ f : RegFun N, ∀ x : regDomainOpens N, A f x = B f x) : A = B :=
  LinearMap.ext fun f ↦ SmoothMap.ext (h f)

/-! ### Multiplication, radial, inverse-difference, and permutation operators -/

@[simp] theorem mulRegOp_apply {N : ℕ} (g f : RegFun N) (x : EuclideanSpace ℝ (Fin N)) :
    (mulRegOp g f).extend x = g.extend x * f.extend x := by
  by_cases hx : x ∈ regDomain N
  · rw [mulRegOp_def, SmoothMap.extend_apply_of_mem _ hx, SmoothMap.extend_apply_of_mem _ hx,
      SmoothMap.extend_apply_of_mem _ hx]
    exact SmoothMap.mulLeftCLM_apply g f ⟨x, hx⟩
  · rw [SmoothMap.extend_apply_of_notMem _ hx, SmoothMap.extend_apply_of_notMem _ hx, zero_mul]

theorem mulRegOp_mul {N : ℕ} (g h : RegFun N) : mulRegOp g * mulRegOp h = mulRegOp (g * h) := by
  rw [mulRegOp_def, mulRegOp_def, mulRegOp_def]
  exact congrArg ContinuousLinearMap.toLinearMap (SmoothMap.mulLeftCLM_mul g h)

theorem mulRegOp_comm {N : ℕ} (g h : RegFun N) : commOp (mulRegOp g) (mulRegOp h) = 0 := by
  rw [commOp_eq_zero_iff, mulRegOp_mul, mulRegOp_mul, mul_comm]

@[simp] theorem coordOp_apply {N : ℕ} (i : Fin N) (f : RegFun N)
    (x : EuclideanSpace ℝ (Fin N)) : (coordOp i f).extend x = (x i : ℂ) * f.extend x := by
  by_cases hx : x ∈ regDomain N
  · rw [coordOp_def, mulRegOp_apply, SmoothMap.extend_apply_of_mem _ hx]
    exact congrArg (· * f.extend x) (SmoothMap.ofContDiffOn_apply _ _ ⟨x, hx⟩)
  · rw [SmoothMap.extend_apply_of_notMem _ hx, SmoothMap.extend_apply_of_notMem _ hx, mul_zero]

theorem coordOp_comm {N : ℕ} (i j : Fin N) : commOp (coordOp i) (coordOp j) = 0 := by
  rw [coordOp_def, coordOp_def]; exact mulRegOp_comm _ _

theorem radFun_apply_of_mem {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (radFun N).extend x = (‖x‖ : ℂ) := by
  rw [SmoothMap.extend_apply_of_mem _ hx, radFun_def]

theorem radPowFun_apply_of_mem {N : ℕ} (α : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (radPowFun N α).extend x = ((‖x‖ ^ α : ℝ) : ℂ) := by
  rw [SmoothMap.extend_apply_of_mem _ hx, radPowFun_def]

theorem radOp_apply_of_mem {N : ℕ} (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (radOp N f).extend x = (‖x‖ : ℂ) * f.extend x := by
  rw [radOp_def, mulRegOp_apply, radFun_apply_of_mem hx]

theorem radInvOp_apply_of_mem {N : ℕ} (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (radInvOp N f).extend x = ((‖x‖⁻¹ : ℝ) : ℂ) * f.extend x := by
  rw [radInvOp_def, mulRegOp_apply, radPowFun_apply_of_mem (-1) hx, Real.rpow_neg_one]

theorem radPowOp_apply_of_mem {N : ℕ} (α : ℝ) (f : RegFun N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (radPowOp N α f).extend x = ((‖x‖ ^ α : ℝ) : ℂ) * f.extend x := by
  rw [radPowOp_def, mulRegOp_apply, radPowFun_apply_of_mem α hx]

theorem radOp_eq_radPowOp_one (N : ℕ) : radOp N = radPowOp N 1 := by
  apply op_ext; intro f x hx
  rw [radOp_apply_of_mem _ hx, radPowOp_apply_of_mem 1 _ hx, Real.rpow_one]

theorem radInvOp_eq_radPowOp_neg_one (N : ℕ) : radInvOp N = radPowOp N (-1) := by
  rw [radInvOp_def, radPowOp_def]

@[simp] theorem radOp_mul_radInvOp (N : ℕ) : radOp N * radInvOp N = 1 := by
  apply op_ext; intro f x hx
  rw [mul_apply_eq_comp, radOp_apply_of_mem _ hx, radInvOp_apply_of_mem _ hx, one_apply_eq_self]
  have hnorm : (‖x‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
  push_cast; rw [← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]

@[simp] theorem radInvOp_mul_radOp (N : ℕ) : radInvOp N * radOp N = 1 := by
  apply op_ext; intro f x hx
  rw [mul_apply_eq_comp, radInvOp_apply_of_mem _ hx, radOp_apply_of_mem _ hx, one_apply_eq_self]
  have hnorm : (‖x‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]

theorem radOp_sq_eq_sum_coordOp_sq (N : ℕ) :
    radOp N * radOp N = ∑ i : Fin N, coordOp i * coordOp i := by
  apply op_ext; intro f x hx
  have hsum : ∀ s : Finset (Fin N),
      ((∑ i ∈ s, coordOp i * coordOp i) f).extend x =
        (∑ i ∈ s, (x i : ℂ) * (x i : ℂ)) * f.extend x := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, RegFun.extend_add,
        ih, mul_apply_eq_comp, coordOp_apply, coordOp_apply]
      ring
  have hnorm2 : (‖x‖ : ℝ) * ‖x‖ = ∑ i : Fin N, x i * x i := by
    rw [← sq, EuclideanSpace.norm_sq_eq]; simp [sq, Real.norm_eq_abs, abs_mul_abs_self]
  rw [mul_apply_eq_comp, radOp_apply_of_mem _ hx, radOp_apply_of_mem _ hx, hsum Finset.univ,
    ← mul_assoc]
  congr 1; exact_mod_cast hnorm2

@[simp] theorem invDiffFun_self {N : ℕ} (i : Fin N) : invDiffFun N i i = 0 :=
  SmoothMap.ext fun _ ↦ by rw [invDiffFun_def]; simp

theorem invDiffFun_apply_of_mem {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (invDiffFun N i j).extend x = ((x i - x j : ℝ)⁻¹ : ℂ) := by
  rw [SmoothMap.extend_apply_of_mem _ hx, invDiffFun_def, ite_eq_right hij]

@[simp] theorem invDiffOp_self {N : ℕ} (i : Fin N) : invDiffOp (N := N) i i = 0 := by
  apply op_ext; intro f x _
  rw [invDiffOp_def, mulRegOp_apply, invDiffFun_self, RegFun.extend_zero, zero_mul,
    LinearMap.zero_apply, RegFun.extend_zero]

theorem invDiffOp_apply_of_mem {N : ℕ} {i j : Fin N} (hij : i ≠ j) (f : RegFun N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (invDiffOp i j f).extend x = ((x i - x j : ℝ)⁻¹ : ℂ) * f.extend x := by
  rw [invDiffOp_def, mulRegOp_apply, invDiffFun_apply_of_mem hij hx]

theorem invDiffOp_swap_indices {N : ℕ} (i j : Fin N) :
    invDiffOp (N := N) i j = -invDiffOp j i := by
  by_cases hij : i = j
  · subst hij; simp
  · apply op_ext; intro f x hx
    rw [invDiffOp_apply_of_mem hij f hx, LinearMap.neg_apply, RegFun.extend_neg,
      invDiffOp_apply_of_mem (Ne.symm hij) f hx]
    push_cast; rw [← neg_sub (x i : ℂ) (x j : ℂ), inv_neg, neg_mul, neg_neg]

@[simp] theorem permOp_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : RegFun N)
    (x : EuclideanSpace ℝ (Fin N)) : (permOp σ f).extend x = f.extend (permVec σ⁻¹ x) := by
  by_cases hx : x ∈ regDomain N
  · have hx' : permVec σ⁻¹ x ∈ regDomain N := mem_regDomain_permVec hx σ⁻¹
    rw [permOp_def, SmoothMap.extend_apply_of_mem _ hx, SmoothMap.extend_apply_of_mem _ hx']
    exact SmoothMap.compCLM_apply ℂ (permVec σ⁻¹) _ _ f ⟨x, hx⟩
  · have hx' : permVec σ⁻¹ x ∉ regDomain N := fun hmem ↦ hx <| by
      have := mem_regDomain_permVec hmem σ; simpa [← permVec_mul] using this
    rw [SmoothMap.extend_apply_of_notMem _ hx, SmoothMap.extend_apply_of_notMem _ hx']

@[simp] theorem permOp_one (N : ℕ) : permOp (1 : Equiv.Perm (Fin N)) = 1 := by
  apply op_ext; intro f x _
  rw [permOp_apply, inv_one, permVec_one, one_apply_eq_self]; rfl

theorem permOp_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permOp (σ * τ) = permOp σ * permOp τ := by
  apply op_ext; intro f x _
  rw [mul_apply_eq_comp, permOp_apply, permOp_apply, permOp_apply, mul_inv_rev, permVec_mul]

@[simp] theorem swapOp_apply {N : ℕ} (i j : Fin N) (f : RegFun N)
    (x : EuclideanSpace ℝ (Fin N)) : (swapOp i j f).extend x = f.extend (swapVec i j x) := by
  rw [swapOp_def, permOp_apply, Equiv.swap_inv, swapVec_def]

@[simp] theorem swapOp_self {N : ℕ} (i : Fin N) : swapOp (N := N) i i = 1 := by
  rw [swapOp_def, Equiv.swap_self]; exact permOp_one N

theorem swapOp_comm {N : ℕ} (i j : Fin N) : swapOp (N := N) i j = swapOp j i := by
  rw [swapOp_def, Equiv.swap_comm, ← swapOp_def]

@[simp] theorem swapOp_mul_self {N : ℕ} (i j : Fin N) : swapOp (N := N) i j * swapOp i j = 1 := by
  rw [swapOp_def, ← permOp_mul, Equiv.swap_mul_self, permOp_one]

theorem permOp_coordOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permOp σ * coordOp i = coordOp (σ i) * permOp σ := by
  apply op_ext; intro f x _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, coordOp_apply, coordOp_apply,
    permOp_apply, permVec_apply, Equiv.Perm.inv_def]; simp

theorem swapOp_coordOp {N : ℕ} (a b i : Fin N) :
    swapOp a b * coordOp i = coordOp (Equiv.swap a b i) * swapOp a b := by
  rw [swapOp_def, permOp_coordOp]

theorem permOp_radOp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permOp σ * radOp N = radOp N * permOp σ := by
  apply op_ext; intro f x hx
  have hx' : permVec σ⁻¹ x ∈ regDomain N := mem_regDomain_permVec hx σ⁻¹
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, radOp_apply_of_mem _ hx',
    radOp_apply_of_mem _ hx, permOp_apply, norm_permVec]

theorem swapOp_radOp {N : ℕ} (i j : Fin N) : swapOp i j * radOp N = radOp N * swapOp i j := by
  rw [swapOp_def, permOp_radOp]

theorem permOp_radPowOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (α : ℝ) :
    permOp σ * radPowOp N α = radPowOp N α * permOp σ := by
  apply op_ext; intro f x hx
  have hx' : permVec σ⁻¹ x ∈ regDomain N := mem_regDomain_permVec hx σ⁻¹
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, radPowOp_apply_of_mem _ _ hx',
    radPowOp_apply_of_mem _ _ hx, permOp_apply, norm_permVec]

theorem permOp_invDiffOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permOp σ * invDiffOp i j = invDiffOp (σ i) (σ j) * permOp σ := by
  by_cases hij : i = j
  · subst hij; simp
  · have hsig : σ i ≠ σ j := σ.injective.ne hij
    apply op_ext; intro f x hx
    have hx' : permVec σ⁻¹ x ∈ regDomain N := mem_regDomain_permVec hx σ⁻¹
    rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, invDiffOp_apply_of_mem hij _ hx',
      invDiffOp_apply_of_mem hsig _ hx, permOp_apply, permVec_apply, permVec_apply]
    simp [Equiv.Perm.inv_def]

theorem swapOp_invDiffOp {N : ℕ} (a b i j : Fin N) :
    swapOp a b * invDiffOp i j =
      invDiffOp (Equiv.swap a b i) (Equiv.swap a b j) * swapOp a b := by
  rw [swapOp_def, permOp_invDiffOp]

/-! ### Partial derivatives and differential commutators -/

theorem pderivOp_apply_of_mem {N : ℕ} (i : Fin N) (f : RegFun N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (pderivOp i f).extend x = fderiv ℝ f.extend x (basisVec i) := by
  rw [pderivOp_def, SmoothMap.extend_apply_of_mem _ hx, basisVec_def]
  change SmoothMap.partialDerivCLM ℂ i f ⟨x, hx⟩ = fderiv ℝ f.extend x (EuclideanSpace.single i 1)
  rw [SmoothMap.partialDerivCLM_apply, SmoothMap.fderivWithin_extend_eq_fderiv f hx]

theorem pderivOp_eq_of_eqOn {N : ℕ} (i : Fin N) {f : RegFun N}
    {F : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N)
    (heq : ∀ y ∈ regDomain N, f.extend y = F y) {F' : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ}
    (hF : HasFDerivAt F F' x) : (pderivOp i f).extend x = F' (basisVec i) := by
  rw [pderivOp_apply_of_mem i f hx]
  have hnhds : f.extend =ᶠ[𝓝 x] F :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨regDomain N, (isOpen_regDomain N).mem_nhds hx, heq⟩
  rw [Filter.EventuallyEq.fderiv_eq hnhds, hF.fderiv]

theorem pderivOp_one {N : ℕ} (i : Fin N) : pderivOp (N := N) i 1 = 0 := by
  rw [pderivOp_def]
  change SmoothMap.partialDerivCLM ℂ i (SmoothMap.const (1 : ℂ)) = 0
  rw [SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_const]

theorem pderivOp_mulReg {N : ℕ} (i : Fin N) (g f : RegFun N) :
    pderivOp i (g * f) = pderivOp i g * f + g * pderivOp i f := by
  have hmul : g * f = SmoothMap.mulLeftCLM (F := ℂ) g f :=
    SmoothMap.ext fun _ ↦ by rw [SmoothMap.mulLeftCLM_apply]; rfl
  rw [pderivOp_def, hmul]
  change SmoothMap.partialDerivCLM ℂ i (SmoothMap.mulLeftCLM g f) = _
  rw [SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_mulLeftCLM]
  refine SmoothMap.ext fun x ↦ ?_
  change (SmoothMap.mulLeftCLM (SmoothMap.lineDerivCLM ℂ (EuclideanSpace.single i 1) g) f +
      SmoothMap.mulLeftCLM g (SmoothMap.lineDerivCLM ℂ (EuclideanSpace.single i 1) f)) x = _
  rw [← SmoothMap.partialDerivCLM_def]
  simp only [add_apply, SmoothMap.mulLeftCLM_apply]
  rfl

theorem pderivOp_coordOp {N : ℕ} (i j : Fin N) :
    commOp (pderivOp i) (coordOp j) = if i = j then 1 else 0 := by
  apply op_ext; intro f x hx
  have hx_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (y j : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j)) x :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasFDerivAt
  have hleft : (pderivOp i (coordOp j f)).extend x =
      (x j : ℂ) * (pderivOp i f).extend x + (if i = j then 1 else 0) * f.extend x := by
    rw [pderivOp_eq_of_eqOn i hx (fun y _ ↦ coordOp_apply j f y) (hx_fderiv.mul (f.hasFDerivAt hx))]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, Complex.ofRealCLM_apply, basisVec_apply, pderivOp_apply_of_mem i f hx]
    by_cases hij : i = j
    · subst hij; simp [add_comm]
    · simp [hij, Ne.symm hij]
  rw [commOp_apply, RegFun.extend_sub, hleft, coordOp_apply]
  by_cases hij : i = j
  · subst hij; simp [hx]
  · simp [hij]

theorem pderivOp_comm {N : ℕ} (i j : Fin N) : commOp (pderivOp i) (pderivOp j) = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  rw [commOp_apply, LinearMap.zero_apply, sub_eq_zero, pderivOp_def, pderivOp_def]
  exact SmoothMap.partialDerivCLM_comm ℂ i j f

theorem permOp_pderivOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permOp σ * pderivOp i = pderivOp (σ i) * permOp σ := by
  apply op_ext; intro f x hx
  have hx' : permVec σ⁻¹ x ∈ regDomain N := mem_regDomain_permVec hx σ⁻¹
  let hlin : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (permVec σ⁻¹).toLinearIsometry.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y ↦ f.extend (hlin y))
      ((fderiv ℝ f.extend (permVec σ⁻¹ x)).comp hlin) x :=
    (f.hasFDerivAt hx').comp x hlin.hasFDerivAt
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, pderivOp_apply_of_mem i f hx',
    pderivOp_eq_of_eqOn (σ i) hx (fun _ _ ↦ permOp_apply σ f _) hcomp,
    ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f.extend (permVec σ⁻¹ x)) (basisVec i) =
    (fderiv ℝ f.extend (permVec σ⁻¹ x)) (permVec σ⁻¹ (basisVec (σ i)))
  rw [permVec_basisVec]; simp

theorem swapOp_pderivOp {N : ℕ} (a b i : Fin N) :
    swapOp a b * pderivOp i = pderivOp (Equiv.swap a b i) * swapOp a b := by
  rw [swapOp_def, permOp_pderivOp]

theorem commOp_pderivOp_radPowOp {N : ℕ} (i : Fin N) (α : ℝ) :
    commOp (pderivOp i) (radPowOp N α) = (α : ℂ) • (coordOp i * radPowOp N (α - 2)) := by
  apply op_ext; intro f x hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  have hr : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin N) ↦ Complex.ofRealCLM ((‖z‖ ^ 2) ^ (α / 2))) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := α / 2)
        (Or.inl (pow_pos hnorm_pos 2).ne'))
  have heq : ∀ y ∈ regDomain N,
      (radPowOp N α f).extend y = Complex.ofRealCLM ((‖y‖ ^ 2) ^ (α / 2)) * f.extend y := by
    intro y hy
    rw [radPowOp_apply_of_mem α f hy]
    change ((‖y‖ ^ α : ℝ) : ℂ) * f.extend y = ((‖y‖ ^ 2) ^ (α / 2) : ℝ) * f.extend y
    congr 2; rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; ring_nf
  rw [commOp_apply, RegFun.extend_sub, pderivOp_eq_of_eqOn i hx heq (hr.mul (f.hasFDerivAt hx))]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, inner_basisVec_right]
  rw [radPowOp_apply_of_mem α _ hx, pderivOp_apply_of_mem i f hx, LinearMap.smul_apply,
    RegFun.extend_smul, mul_apply_eq_comp, coordOp_apply, radPowOp_apply_of_mem (α - 2) f hx]
  have h1 : (‖x‖ ^ 2) ^ (α / 2 - 1) = ‖x‖ ^ (α - 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le]; ring_nf
  have h2 : (‖x‖ ^ 2) ^ (α / 2) = ‖x‖ ^ α := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le]; ring_nf
  rw [h1, h2]; push_cast; ring

theorem commOp_pderivOp_radOp {N : ℕ} (i : Fin N) :
    commOp (pderivOp i) (radOp N) = coordOp i * radInvOp N := by
  have hr := commOp_pderivOp_radPowOp i 1
  rw [← radOp_eq_radPowOp_one, show (1 : ℝ) - 2 = -1 by norm_num,
    ← radInvOp_eq_radPowOp_neg_one] at hr
  simpa using hr

theorem commOp_pderivOp_invDiffOp {N : ℕ} (i j k : Fin N) :
    commOp (pderivOp i) (invDiffOp j k) =
      if j = k then 0
      else if i = j then -(invDiffOp j k * invDiffOp j k)
      else if i = k then invDiffOp j k * invDiffOp j k
      else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp [commOp_def]
  · rw [ite_eq_right hjk]
    apply op_ext; intro f x hx
    have hdiff_ne : x j - x k ≠ 0 := sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 j k hjk)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y j - y k)
        (EuclideanSpace.proj j - EuclideanSpace.proj k) x :=
      (EuclideanSpace.proj j - EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
    have hinv := Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_inv' hdiff_ne).comp x hlin)
    have heq : ∀ y ∈ regDomain N, (invDiffOp j k f).extend y =
        ((Complex.ofRealCLM ∘ Inv.inv ∘ fun z : EuclideanSpace ℝ (Fin N) ↦ z j - z k) *
          f.extend) y := fun y hy ↦ by
      rw [invDiffOp_apply_of_mem hjk f hy]; simp [Complex.ofRealCLM_apply]
    rw [commOp_apply, RegFun.extend_sub, pderivOp_eq_of_eqOn i hx heq (hinv.mul (f.hasFDerivAt hx)),
      invDiffOp_apply_of_mem hjk (pderivOp i f) hx, pderivOp_apply_of_mem i f hx]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, sub_apply, PiLp.proj_apply, basisVec_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Ne.symm hjk, ite_false, LinearMap.neg_apply, RegFun.extend_neg,
        mul_apply_eq_comp, invDiffOp_apply_of_mem hjk _ hx]
      push_cast; ring
    · rw [ite_eq_right hij]
      by_cases hik : i = k
      · subst hik
        simp only [Ne.symm hij, ite_false, ite_true, mul_apply_eq_comp,
          invDiffOp_apply_of_mem hjk _ hx]
        push_cast; ring
      · rw [ite_eq_right hik]; simp [Ne.symm hij, Ne.symm hik]

/-! ### Composite operator identities -/

theorem stdMomSqOp_eq_neg_laplacianOp (N : ℕ) : stdMomSqOp N = -laplacianOp N := by
  rw [stdMomSqOp_def, laplacianOp_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

theorem momSqOp_eq_neg_sum_dunklOp_sq (N : ℕ) (g : ℝ) :
    momSqOp N g = -∑ i : Fin N, dunklOp g i * dunklOp g i := by
  rw [momSqOp_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dunklMomOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
    neg_one_smul]

theorem exchangeMatOp_symm {N : ℕ} (g : ℝ) (i j : Fin N) :
    exchangeMatOp (N := N) g i j = exchangeMatOp g j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [exchangeMatOp_def, ite_eq_right hij, exchangeMatOp_def, ite_eq_right (Ne.symm hij),
      swapOp_comm]

end

end Papers.arxiv_2603_21325
