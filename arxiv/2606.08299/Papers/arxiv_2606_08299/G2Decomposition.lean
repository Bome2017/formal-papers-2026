module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.G2Contractions

/-!
# Orthogonal $G_2$-Decomposition of $W = \mathbb{O} \otimes_{\mathbb{R}} V$

Formalizes the submodules of $\mathrm{End}(V)$ corresponding to the $G_2$-invariant decomposition
$W \cong \mathbf{1} \oplus \mathbf{7}_{\mathrm{re}} \oplus \mathbf{7}_{\mathrm{im}} \oplus
\mathbf{14} \oplus \mathbf{27}$, proves exact dimensions $(1, 7, 7, 14, 27)$, pairwise
orthogonality, the internal direct sum `g2Rep_isInternal`, the canonical $G_2$-equivariant
projections `proj1Coeff`, `proj7ImagVec`, `proj14End`, `proj27End`, and $G_2$-invariance of
every summand.

## Main declarations

- `Papers.arxiv_2606_08299.scalarEnd`, `Papers.arxiv_2606_08299.crossEndSubmodule`,
  `Papers.arxiv_2606_08299.skewEnd`, `Papers.arxiv_2606_08299.g2SubalgebraEnd`,
  `Papers.arxiv_2606_08299.symmEnd`, `Papers.arxiv_2606_08299.symmTracelessEnd`:
  invariant endomorphism submodules of $V$.
- `Papers.arxiv_2606_08299.g2Rep1`, `Papers.arxiv_2606_08299.g2Rep7Real`,
  `Papers.arxiv_2606_08299.g2Rep7Imag`, `Papers.arxiv_2606_08299.g2Rep14`,
  `Papers.arxiv_2606_08299.g2Rep27`: the five orthogonal $G_2$-summands of $W$.
- `Papers.arxiv_2606_08299.g2Summand`, `Papers.arxiv_2606_08299.g2Rep_isInternal`:
  indexed orthogonal internal direct sum decomposition of $W$.
- `Papers.arxiv_2606_08299.proj1Coeff`, `Papers.arxiv_2606_08299.proj7ImagVec`,
  `Papers.arxiv_2606_08299.proj14End`, `Papers.arxiv_2606_08299.proj27End`:
  canonical $G_2$-equivariant component projections.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct

section G2Decomposition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Invariant submodules of $\mathrm{End}(V)$ -/

variable (V) in
/-- Scalar endomorphisms $\mathbb{R} \cdot \mathrm{id} \subset \mathrm{End}(V)$. -/
def scalarEnd : Submodule ℝ (V →ₗ[ℝ] V) :=
  Submodule.span ℝ {LinearMap.id}

theorem mem_scalarEnd_iff {A : V →ₗ[ℝ] V} :
    A ∈ scalarEnd V ↔ ∃ c : ℝ, A = c • LinearMap.id := by
  rw [scalarEnd, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- The $7$-dimensional cross-product subspace $\Lambda^2_7 V \subset \mathrm{End}(V)$. -/
def crossEndSubmodule (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Submodule ℝ (V →ₗ[ℝ] V) :=
  LinearMap.range (crossEndLM iso)

theorem mem_crossEndSubmodule_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V} :
    A ∈ crossEndSubmodule iso ↔ ∃ u : V, A = crossEnd iso u := by
  simp only [crossEndSubmodule, LinearMap.mem_range, crossEndLM_apply]
  exact exists_congr fun _ ↦ eq_comm

variable (V) in
/-- Skew-adjoint endomorphisms $\mathfrak{so}(V) \subset \mathrm{End}(V)$. -/
def skewEnd : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A | ∀ x y : V, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ}
  zero_mem' x y := by simp
  add_mem' hA hB x y := by simp [inner_add_left, inner_add_right, hA x y, hB x y]; ring
  smul_mem' r {A} hA x y := by simp [real_inner_smul_left, real_inner_smul_right, hA x y]

theorem mem_skewEnd_iff {A : V →ₗ[ℝ] V} :
    A ∈ skewEnd V ↔ ∀ x y : V, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := Iff.rfl

theorem mem_skewEnd_iff_adjoint (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V} :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    A ∈ skewEnd V ↔ LinearMap.adjoint A = -A := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  dsimp only
  rw [mem_skewEnd_iff, eq_comm, LinearMap.eq_adjoint_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [LinearMap.neg_apply, inner_neg_left, neg_eq_iff_eq_neg, eq_comm]

/-- The Lie algebra $\mathfrak{g}_2 \cong \Lambda^2_{14} V \subset \mathfrak{so}(V)$ of
skew-adjoint endomorphisms annihilated by `crossContract iso`. -/
def g2SubalgebraEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A | A ∈ skewEnd V ∧ crossContract iso A = 0}
  zero_mem' := ⟨(skewEnd V).zero_mem, map_zero _⟩
  add_mem' hA hB := ⟨(skewEnd V).add_mem hA.1 hB.1, by simp [hA.2, hB.2]⟩
  smul_mem' r {_} hA := ⟨(skewEnd V).smul_mem r hA.1, by simp [hA.2]⟩

theorem mem_g2SubalgebraEnd_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V} :
    A ∈ g2SubalgebraEnd iso ↔ A ∈ skewEnd V ∧ crossContract iso A = 0 := Iff.rfl

theorem psiContract_of_g2SubalgebraEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V}
    (hA : A ∈ g2SubalgebraEnd iso) : psiContract iso A = (-2 : ℝ) • A := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have hadj : -A = LinearMap.adjoint A := ((mem_skewEnd_iff_adjoint iso).mp hA.1).symm
  have h := crossEnd_crossContract iso A
  dsimp only at h
  rw [hA.2, crossEnd_zero_left, ← hadj, sub_neg_eq_add] at h
  ext v
  have hv := LinearMap.congr_fun h v
  simp only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply] at hv ⊢
  calc psiContract iso A v = (A v + A v + psiContract iso A v) - (2 : ℝ) • A v := by module
    _ = (-2 : ℝ) • A v := by rw [← hv]; module

variable (V) in
/-- Self-adjoint endomorphisms $S^2 V \subset \mathrm{End}(V)$. -/
def symmEnd : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A | A.IsSymmetric}
  zero_mem' := LinearMap.IsSymmetric.zero
  add_mem' hA hB := hA.add hB
  smul_mem' r {_} hA := hA.smul (conj_trivial r)

theorem mem_symmEnd_iff {A : V →ₗ[ℝ] V} : A ∈ symmEnd V ↔ A.IsSymmetric := Iff.rfl

variable (V) in
/-- Traceless self-adjoint endomorphisms $S^2_0 V \subset \mathrm{End}(V)$. -/
def symmTracelessEnd : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A | A.IsSymmetric ∧ LinearMap.trace ℝ V A = 0}
  zero_mem' := ⟨LinearMap.IsSymmetric.zero, map_zero _⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, by simp [hA.2, hB.2]⟩
  smul_mem' r {_} hA := ⟨hA.1.smul (conj_trivial r), by simp [hA.2]⟩

theorem mem_symmTracelessEnd_iff {A : V →ₗ[ℝ] V} :
    A ∈ symmTracelessEnd V ↔ A.IsSymmetric ∧ LinearMap.trace ℝ V A = 0 := Iff.rfl

theorem crossEndSubmodule_le_skewEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    crossEndSubmodule iso ≤ skewEnd V := fun _ ⟨u, hu⟩ x y ↦ by
  rw [← hu, crossEndLM_apply]; exact inner_crossEnd_skew iso u x y

theorem scalarEnd_le_symmEnd : scalarEnd V ≤ symmEnd V := by
  rw [scalarEnd, Submodule.span_singleton_le_iff_mem]; exact LinearMap.IsSymmetric.id

private theorem trace_id_eq_seven (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    LinearMap.trace ℝ V (LinearMap.id : V →ₗ[ℝ] V) = 7 := by
  let e := fanoBasis.map iso.symm
  rw [LinearMap.trace_eq_sum_inner _ e]; simp [e.orthonormal.1]

private theorem trace_adjoint_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    LinearMap.trace ℝ V (LinearMap.adjoint A) = LinearMap.trace ℝ V A := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  dsimp only
  let e := fanoBasis.map iso.symm
  rw [LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.adjoint_inner_right, real_inner_comm]

theorem crossEndLM_injective (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Function.Injective (crossEndLM iso) := fun u₁ u₂ h ↦ by
  have hcc := congrArg (crossContract iso) h
  simp only [crossEndLM_apply, crossContract_crossEnd] at hcc
  exact smul_right_injective V (by norm_num : (6 : ℝ) ≠ 0) hcc

theorem finrank_scalarEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (scalarEnd V) = 1 := by
  rw [scalarEnd, finrank_span_singleton]
  intro h
  have h7 := congrArg (LinearMap.trace ℝ V) h
  rw [trace_id_eq_seven iso, map_zero] at h7; norm_num at h7

theorem finrank_crossEndSubmodule (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (crossEndSubmodule iso) = 7 := by
  rw [crossEndSubmodule, LinearMap.finrank_range_of_inj (crossEndLM_injective iso),
    finrank_eq_seven iso]

private def rankOneEnd (a b : V) : V →ₗ[ℝ] V := (innerₛₗ ℝ a).smulRight b

private theorem rankOneEnd_apply (a b x : V) : rankOneEnd a b x = ⟪a, x⟫_ℝ • b := by rfl

private theorem trace_rankOneEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : V) :
    LinearMap.trace ℝ V (rankOneEnd a b) = ⟪a, b⟫_ℝ := by
  let e := fanoBasis.map iso.symm
  rw [LinearMap.trace_eq_sum_inner _ e]
  have hsum : ∑ i : Fin 7, ⟪e i, rankOneEnd a b (e i)⟫_ℝ =
      ∑ i : Fin 7, ⟪a, e i⟫_ℝ * ⟪e i, b⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [rankOneEnd_apply, real_inner_smul_right, mul_comm]
  rw [hsum, e.sum_inner_mul_inner]

private def matrixToEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    (Fin 7 → Fin 7 → ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V) where
  toFun m := ∑ i : Fin 7, ∑ j : Fin 7, m i j •
    rankOneEnd (fanoBasis.map iso.symm i) (fanoBasis.map iso.symm j)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]; rfl

private theorem inner_matrixToEnd_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (m : Fin 7 → Fin 7 → ℝ)
    (x y : V) :
    ⟪matrixToEnd iso m x, y⟫_ℝ = ∑ i : Fin 7, ∑ j : Fin 7,
      m i j * ⟪fanoBasis.map iso.symm i, x⟫_ℝ * ⟪fanoBasis.map iso.symm j, y⟫_ℝ := by
  change ⟪(∑ i : Fin 7, ∑ j : Fin 7, m i j •
    rankOneEnd (fanoBasis.map iso.symm i) (fanoBasis.map iso.symm j)) x, y⟫_ℝ = _
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, rankOneEnd_apply, sum_inner,
    real_inner_smul_left, mul_assoc]

private theorem inner_matrixToEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (m : Fin 7 → Fin 7 → ℝ)
    (a b : Fin 7) :
    ⟪matrixToEnd iso m (fanoBasis.map iso.symm a), fanoBasis.map iso.symm b⟫_ℝ = m a b := by
  rw [inner_matrixToEnd_apply]
  simp_rw [orthonormal_iff_ite.1 (fanoBasis.map iso.symm).orthonormal]; simp

private theorem matrixToEnd_inner (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    matrixToEnd iso (fun i j ↦ ⟪A (fanoBasis.map iso.symm i), fanoBasis.map iso.symm j⟫_ℝ) =
      A := by
  let e := fanoBasis.map iso.symm
  refine e.toBasis.ext fun a ↦ ext_inner_right ℝ fun b ↦ ?_
  dsimp only [OrthonormalBasis.coe_toBasis]
  nth_rw 1 [← e.sum_repr' b]; nth_rw 2 [← e.sum_repr' b]
  simp_rw [inner_sum, real_inner_smul_right]
  dsimp only [e]
  simp_rw [inner_matrixToEnd]

private theorem matrixToEnd_inner_sign (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {m : Fin 7 → Fin 7 → ℝ}
    {s : ℝ} (hm : ∀ i j, m i j = s * m j i) (x y : V) :
    ⟪matrixToEnd iso m x, y⟫_ℝ = s * ⟪x, matrixToEnd iso m y⟫_ℝ := by
  conv_rhs => rw [real_inner_comm]
  rw [inner_matrixToEnd_apply, inner_matrixToEnd_apply, Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i j]; ring

private def skewEquivCoords (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    skewEnd V ≃ₗ[ℝ] ({p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) :=
  let e := fanoBasis.map iso.symm
  let mFun (c : {p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) (i j : Fin 7) : ℝ :=
    if h : i < j then c ⟨(i, j), h⟩ else if h' : j < i then -c ⟨(j, i), h'⟩ else 0
  { toFun := fun A p ↦ ⟪A.1 (e p.1.1), e p.1.2⟫_ℝ
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [inner_add_left]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [real_inner_smul_left]
    invFun := fun c ↦ ⟨matrixToEnd iso (mFun c), fun x y ↦ by
      rw [matrixToEnd_inner_sign iso (s := -1) (fun i j ↦ by
        rcases lt_trichotomy i j with h | rfl | h
        · simp [mFun, h, lt_asymm h]
        · simp [mFun]
        · simp [mFun, h, lt_asymm h]), neg_one_mul]⟩
    left_inv := fun A ↦ Subtype.ext <| by
      refine (congrArg (matrixToEnd iso) (funext₂ fun i j ↦ ?_)).trans (matrixToEnd_inner iso A.1)
      dsimp only [mFun]; split_ifs with hij hji
      · rfl
      · have h := A.2 (e j) (e i); rw [real_inner_comm (A.1 (e i)) (e j)] at h; rw [h, neg_neg]
      · obtain rfl : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        have h := A.2 (e i) (e i); rw [real_inner_comm (A.1 (e i)) (e i)] at h; linarith
    right_inv := fun c ↦ funext fun ⟨⟨i, j⟩, hij⟩ ↦ by
      dsimp only; rw [inner_matrixToEnd]; simp [mFun, hij] }

private def symmEquivCoords (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    symmEnd V ≃ₗ[ℝ] ({p : Fin 7 × Fin 7 // p.1 ≤ p.2} → ℝ) :=
  let e := fanoBasis.map iso.symm
  let mFun (c : {p : Fin 7 × Fin 7 // p.1 ≤ p.2} → ℝ) (i j : Fin 7) : ℝ :=
    if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_lt (lt_of_not_ge h)⟩
  { toFun := fun A p ↦ ⟪A.1 (e p.1.1), e p.1.2⟫_ℝ
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [inner_add_left]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [real_inner_smul_left]
    invFun := fun c ↦ ⟨matrixToEnd iso (mFun c), fun x y ↦ by
      rw [matrixToEnd_inner_sign iso (s := 1) (fun i j ↦ by
        rcases lt_trichotomy i j with h | rfl | h
        · simp [mFun, le_of_lt h, not_le_of_gt h]
        · simp [mFun]
        · simp [mFun, le_of_lt h, not_le_of_gt h]), one_mul]⟩
    left_inv := fun A ↦ Subtype.ext <| by
      refine (congrArg (matrixToEnd iso) (funext₂ fun i j ↦ ?_)).trans (matrixToEnd_inner iso A.1)
      dsimp only [mFun]; split_ifs with h
      · rfl
      · exact (A.2 (e j) (e i)).trans (real_inner_comm _ _)
    right_inv := fun c ↦ funext fun ⟨⟨i, j⟩, hij⟩ ↦ by
      dsimp only; rw [inner_matrixToEnd]; simp [mFun, hij] }

theorem finrank_skewEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ (skewEnd V) = 21 := by
  rw [(skewEquivCoords iso).finrank_eq, Module.finrank_pi,
    show Fintype.card {p : Fin 7 × Fin 7 // p.1 < p.2} = 21 by decide]

theorem finrank_symmEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ (symmEnd V) = 28 := by
  rw [(symmEquivCoords iso).finrank_eq, Module.finrank_pi,
    show Fintype.card {p : Fin 7 × Fin 7 // p.1 ≤ p.2} = 28 by decide]

theorem skewEnd_eq_sup (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    skewEnd V = crossEndSubmodule iso ⊔ g2SubalgebraEnd iso ∧
      Disjoint (crossEndSubmodule iso) (g2SubalgebraEnd iso) := by
  refine ⟨le_antisymm (fun A hA ↦ ?_) (sup_le (crossEndSubmodule_le_skewEnd iso) fun _ h ↦ h.1),
    disjoint_iff.mpr (le_bot_iff.mp ?_)⟩
  · let u := (1 / 6 : ℝ) • crossContract iso A
    have h1 : crossEnd iso u ∈ crossEndSubmodule iso := ⟨u, crossEndLM_apply iso u⟩
    have h2 : A - crossEnd iso u ∈ g2SubalgebraEnd iso :=
      ⟨(skewEnd V).sub_mem hA (crossEndSubmodule_le_skewEnd iso h1),
        by simp [u, crossEnd_smul_left, crossContract_crossEnd, smul_smul]⟩
    exact (show crossEnd iso u + (A - crossEnd iso u) = A by abel) ▸ Submodule.add_mem_sup h1 h2
  · rintro A ⟨⟨u, rfl⟩, ⟨_, hcc⟩⟩
    have hu : u = 0 := smul_right_injective V (by norm_num : (6 : ℝ) ≠ 0) (by simpa using hcc)
    subst hu; simp

theorem symmEnd_eq_sup (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    symmEnd V = scalarEnd V ⊔ symmTracelessEnd V ∧
      Disjoint (scalarEnd V) (symmTracelessEnd V) := by
  refine ⟨le_antisymm (fun A hA ↦ ?_) (sup_le scalarEnd_le_symmEnd fun _ h ↦ h.1),
    disjoint_iff.mpr (le_bot_iff.mp ?_)⟩
  · let c := LinearMap.trace ℝ V A / 7
    have h1 : c • (LinearMap.id : V →ₗ[ℝ] V) ∈ scalarEnd V := mem_scalarEnd_iff.mpr ⟨c, rfl⟩
    have h2 : A - c • (LinearMap.id : V →ₗ[ℝ] V) ∈ symmTracelessEnd V :=
      ⟨hA.sub (LinearMap.IsSymmetric.id.smul (conj_trivial c)), by simp [c, trace_id_eq_seven iso]⟩
    exact (show c • LinearMap.id + (A - c • LinearMap.id) = A by abel) ▸ Submodule.add_mem_sup h1 h2
  · rintro A ⟨h1, ⟨_, htr⟩⟩
    obtain ⟨c, rfl⟩ := mem_scalarEnd_iff.mp h1
    simp only [map_smul, trace_id_eq_seven iso, smul_eq_mul, mul_eq_zero,
      OfNat.ofNat_ne_zero, or_false] at htr
    subst htr; simp

theorem finrank_g2SubalgebraEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (g2SubalgebraEnd iso) = 14 := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have ⟨hsup, hdisj⟩ := skewEnd_eq_sup iso
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq (crossEndSubmodule iso) (g2SubalgebraEnd iso)
  rw [← hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_skewEnd iso,
    finrank_crossEndSubmodule iso] at hsum; omega

theorem finrank_symmTracelessEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (symmTracelessEnd V) = 27 := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have ⟨hsup, hdisj⟩ := symmEnd_eq_sup iso
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (scalarEnd V) (symmTracelessEnd V)
  rw [← hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_symmEnd iso,
    finrank_scalarEnd iso] at hsum; omega

/-! ### The five orthogonal $G_2$-summands of $W$ -/

/-- The $1$-dimensional $G_2$-invariant summand $\mathbf{1} \subset W$ spanned by the metric
tensor $\sum_i \hat e_i \otimes e_i$. -/
def g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Submodule ℝ (octW V) :=
  Submodule.map (tensorOfEndLM iso) (scalarEnd V)

theorem g2Rep1_eq_span (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep1 iso = Submodule.span ℝ {tensorOfEnd iso LinearMap.id} := by
  rw [g2Rep1, scalarEnd, Submodule.map_span, Set.image_singleton, tensorOfEndLM_apply]

theorem mem_g2Rep1_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} :
    w ∈ g2Rep1 iso ↔ ∃ c : ℝ, w = c • tensorOfEnd iso LinearMap.id := by
  rw [g2Rep1_eq_span, Submodule.mem_span_singleton]; exact exists_congr fun _ ↦ eq_comm

variable (V) in
/-- The first $7$-dimensional $G_2$-invariant summand $\mathbf{7}_{\mathrm{re}} = 1 \otimes V
\subset W$. -/
def g2Rep7Real : Submodule ℝ (octW V) := LinearMap.range (tensorOfRealLM V)

theorem mem_g2Rep7Real_iff {w : octW V} : w ∈ g2Rep7Real V ↔ ∃ v : V, w = tensorOfReal v := by
  simp only [g2Rep7Real, LinearMap.mem_range, tensorOfRealLM_apply]
  exact exists_congr fun _ ↦ eq_comm

/-- The second $7$-dimensional $G_2$-invariant summand $\mathbf{7}_{\mathrm{im}} \cong
\Lambda^2_7 V \subset W$. -/
def g2Rep7Imag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Submodule ℝ (octW V) :=
  Submodule.map (tensorOfEndLM iso) (crossEndSubmodule iso)

theorem mem_g2Rep7Imag_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} :
    w ∈ g2Rep7Imag iso ↔ ∃ u : V, w = tensorOfEnd iso (crossEnd iso u) :=
  ⟨fun ⟨_, hA, hw⟩ ↦ let ⟨u, hu⟩ := (mem_crossEndSubmodule_iff iso).mp hA
    ⟨u, hw.symm.trans (by simp [hu])⟩,
   fun ⟨u, hw⟩ ↦ ⟨crossEnd iso u, (mem_crossEndSubmodule_iff iso).mpr ⟨u, rfl⟩, by simp [hw]⟩⟩

/-- The $14$-dimensional $G_2$-invariant summand $\mathbf{14} \cong \mathfrak{g}_2 \subset W$. -/
def g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Submodule ℝ (octW V) :=
  Submodule.map (tensorOfEndLM iso) (g2SubalgebraEnd iso)

theorem mem_g2Rep14_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} :
    w ∈ g2Rep14 iso ↔ ∃ A ∈ g2SubalgebraEnd iso, w = tensorOfEnd iso A :=
  ⟨fun ⟨A, hA, hw⟩ ↦ ⟨A, hA, hw.symm.trans (tensorOfEndLM_apply iso A)⟩,
    fun ⟨A, hA, hw⟩ ↦ ⟨A, hA, (tensorOfEndLM_apply iso A).trans hw.symm⟩⟩

/-- The $27$-dimensional $G_2$-invariant summand $\mathbf{27} \cong S^2_0 V \subset W$. -/
def g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Submodule ℝ (octW V) :=
  Submodule.map (tensorOfEndLM iso) (symmTracelessEnd V)

theorem mem_g2Rep27_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} :
    w ∈ g2Rep27 iso ↔ ∃ A ∈ symmTracelessEnd V, w = tensorOfEnd iso A :=
  ⟨fun ⟨A, hA, hw⟩ ↦ ⟨A, hA, hw.symm.trans (tensorOfEndLM_apply iso A)⟩,
    fun ⟨A, hA, hw⟩ ↦ ⟨A, hA, (tensorOfEndLM_apply iso A).trans hw.symm⟩⟩

private theorem tensorOfEndLM_inj (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Function.Injective (tensorOfEndLM iso) := fun _ _ h ↦
  tensorOfEnd_injective iso (by simpa using h)

private theorem finrank_map_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (S : Submodule ℝ (V →ₗ[ℝ] V)) :
    Module.finrank ℝ (Submodule.map (tensorOfEndLM iso) S) = Module.finrank ℝ S :=
  (Submodule.equivMapOfInjective (tensorOfEndLM iso) (tensorOfEndLM_inj iso) S).symm.finrank_eq

theorem finrank_g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ (g2Rep1 iso) = 1 := by
  rw [g2Rep1, finrank_map_tensorOfEnd, finrank_scalarEnd iso]

theorem finrank_g2Rep7Real (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (g2Rep7Real V) = 7 := by
  rw [g2Rep7Real,
    LinearMap.finrank_range_of_inj (fun _ _ h ↦ tensorOfReal_injective (by simpa using h)),
    finrank_eq_seven iso]

theorem finrank_g2Rep7Imag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (g2Rep7Imag iso) = 7 := by
  rw [g2Rep7Imag, finrank_map_tensorOfEnd, finrank_crossEndSubmodule iso]

theorem finrank_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ (g2Rep14 iso) = 14 := by
  rw [g2Rep14, finrank_map_tensorOfEnd, finrank_g2SubalgebraEnd iso]

theorem finrank_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Module.finrank ℝ (g2Rep27 iso) = 27 := by
  rw [g2Rep27, finrank_map_tensorOfEnd, finrank_symmTracelessEnd iso]

theorem inner_tensorOfEnd_skew_symm (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A B : V →ₗ[ℝ] V}
    (hA : A ∈ skewEnd V) (hB : B ∈ symmEnd V) :
    ⟪tensorOfEnd iso A, tensorOfEnd iso B⟫_ℝ = 0 := by
  let e := fanoBasis.map iso.symm
  rw [inner_tensorOfEnd_tensorOfEnd iso e A B]
  have hdouble : ∑ i : Fin 7, ⟪A (e i), B (e i)⟫_ℝ =
      ∑ i : Fin 7, ∑ j : Fin 7, ⟪A (e i), e j⟫_ℝ * ⟪e j, B (e i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ (e.sum_inner_mul_inner (A (e i)) (B (e i))).symm
  have hneg : ∑ i : Fin 7, ⟪A (e i), B (e i)⟫_ℝ = -(∑ i : Fin 7, ⟪A (e i), B (e i)⟫_ℝ) := by
    conv_lhs => rw [hdouble, Finset.sum_comm]
    rw [hdouble, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hA (e i) (e j), real_inner_comm (A (e j)) (e i),
          real_inner_comm (B (e i)) (e j), hB (e i) (e j)]; ring
  exact eq_zero_of_neg_eq hneg.symm

theorem trace_eq_zero_of_mem_skewEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {A : V →ₗ[ℝ] V}
    (hA : A ∈ skewEnd V) : LinearMap.trace ℝ V A = 0 := by
  let e := fanoBasis.map iso.symm
  rw [LinearMap.trace_eq_sum_inner A e]
  exact Finset.sum_eq_zero fun i _ ↦ by
    linarith [hA (e i) (e i), real_inner_comm (e i) (A (e i))]

theorem isOrtho_g2Rep7Real_g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : g2Rep7Real V ⟂ g2Rep1 iso :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
    obtain ⟨v, rfl⟩ := mem_g2Rep7Real_iff.mp h1; obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp h2
    simp [real_inner_smul_right]

theorem isOrtho_g2Rep7Real_g2Rep7Imag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep7Real V ⟂ g2Rep7Imag iso := Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
  obtain ⟨v, rfl⟩ := mem_g2Rep7Real_iff.mp h1; obtain ⟨u, rfl⟩ := (mem_g2Rep7Imag_iff iso).mp h2
  exact inner_tensorOfReal_tensorOfEnd_eq_zero iso v _

theorem isOrtho_g2Rep7Real_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep7Real V ⟂ g2Rep14 iso := Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
  obtain ⟨v, rfl⟩ := mem_g2Rep7Real_iff.mp h1; obtain ⟨A, _, rfl⟩ := (mem_g2Rep14_iff iso).mp h2
  exact inner_tensorOfReal_tensorOfEnd_eq_zero iso v A

theorem isOrtho_g2Rep7Real_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep7Real V ⟂ g2Rep27 iso := Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
  obtain ⟨v, rfl⟩ := mem_g2Rep7Real_iff.mp h1; obtain ⟨A, _, rfl⟩ := (mem_g2Rep27_iff iso).mp h2
  exact inner_tensorOfReal_tensorOfEnd_eq_zero iso v A

theorem isOrtho_g2Rep1_g2Rep7Imag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep1 iso ⟂ g2Rep7Imag iso := Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
  obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp h1; obtain ⟨u, rfl⟩ := (mem_g2Rep7Imag_iff iso).mp h2
  rw [real_inner_comm, real_inner_smul_right,
    inner_tensorOfEnd_skew_symm iso (inner_crossEnd_skew iso u) LinearMap.IsSymmetric.id, mul_zero]

theorem isOrtho_g2Rep1_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : g2Rep1 iso ⟂ g2Rep14 iso :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
    obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp h1
    obtain ⟨A, hA, rfl⟩ := (mem_g2Rep14_iff iso).mp h2
    rw [real_inner_comm, real_inner_smul_right,
      inner_tensorOfEnd_skew_symm iso hA.1 LinearMap.IsSymmetric.id, mul_zero]

theorem isOrtho_g2Rep1_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : g2Rep1 iso ⟂ g2Rep27 iso :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
    obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp h1
    obtain ⟨B, hB, rfl⟩ := (mem_g2Rep27_iff iso).mp h2
    let e := fanoBasis.map iso.symm
    rw [real_inner_smul_left, inner_tensorOfEnd_tensorOfEnd iso e]
    simp only [LinearMap.id_apply, ← LinearMap.trace_eq_sum_inner B e, hB.2, mul_zero]

theorem isOrtho_g2Rep7Imag_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep7Imag iso ⟂ g2Rep14 iso := Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
  obtain ⟨u, rfl⟩ := (mem_g2Rep7Imag_iff iso).mp h1
  obtain ⟨B, hB, rfl⟩ := (mem_g2Rep14_iff iso).mp h2
  let e := fanoBasis.map iso.symm
  rw [inner_tensorOfEnd_tensorOfEnd iso e, ← inner_crossContract iso e B u, hB.2, inner_zero_left]

theorem isOrtho_g2Rep7Imag_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep7Imag iso ⟂ g2Rep27 iso := Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
  obtain ⟨u, rfl⟩ := (mem_g2Rep7Imag_iff iso).mp h1
  obtain ⟨B, hB, rfl⟩ := (mem_g2Rep27_iff iso).mp h2
  exact inner_tensorOfEnd_skew_symm iso (inner_crossEnd_skew iso u) hB.1

theorem isOrtho_g2Rep14_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : g2Rep14 iso ⟂ g2Rep27 iso :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ h2 ↦ by
    obtain ⟨A, hA, rfl⟩ := (mem_g2Rep14_iff iso).mp h1
    obtain ⟨B, hB, rfl⟩ := (mem_g2Rep27_iff iso).mp h2
    exact inner_tensorOfEnd_skew_symm iso hA.1 hB.1

/-! ### Canonical $G_2$-equivariant component projections and direct sum -/

private def adjEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) :=
  let _ : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  { toFun := LinearMap.adjoint, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

private theorem adjEnd_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    adjEnd iso A = LinearMap.adjoint A := rfl

private theorem conjG2_adjEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (A : V →ₗ[ℝ] V) :
    adjEnd iso (conjG2 iso g A) = conjG2 iso g (adjEnd iso A) := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [adjEnd_eq, LinearMap.adjoint_inner_left, real_inner_comm (conjG2 iso g A y) x, conjG2_inner,
    conjG2_inner, adjEnd_eq, LinearMap.adjoint_inner_left, real_inner_comm]

private theorem crossContract_adjEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    crossContract iso (adjEnd iso A) = -crossContract iso A := by
  have hsym : (A + adjEnd iso A).IsSymmetric := fun x y ↦ by
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, adjEnd_eq,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, real_inner_comm (A y) x]; ring
  have h0 := crossContract_of_isSymmetric iso hsym
  rw [map_add] at h0; exact eq_neg_of_add_eq_zero_right h0

/-- Canonical projection of $w \in W$ onto its $\mathbf{1}$-component coefficient
$\frac{1}{7}\mathrm{tr}(A_{\mathrm{im}}(w))$. -/
def proj1Coeff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] ℝ :=
  (1 / 7 : ℝ) • (LinearMap.trace ℝ V ∘ₗ imagEndPart iso)

theorem proj1Coeff_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    proj1Coeff iso w = (1 / 7 : ℝ) * LinearMap.trace ℝ V (imagEndPart iso w) := by
  simp only [proj1Coeff, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]

/-- Canonical projection of $w \in W$ onto the vector $u \in V$ representing its
$\mathbf{7}_{\mathrm{im}}$-component `tensorOfEnd iso (crossEnd iso u)`. -/
def proj7ImagVec (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] V :=
  (1 / 6 : ℝ) • (crossContract iso ∘ₗ imagEndPart iso)

theorem proj7ImagVec_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    proj7ImagVec iso w = (1 / 6 : ℝ) • crossContract iso (imagEndPart iso w) := by
  simp only [proj7ImagVec, LinearMap.smul_apply, LinearMap.comp_apply]

private def proj14LM (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] (V →ₗ[ℝ] V) :=
  (1 / 2 : ℝ) • (imagEndPart iso - adjEnd iso ∘ₗ imagEndPart iso) -
    crossEndLM iso ∘ₗ proj7ImagVec iso

private theorem proj14LM_mem (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    proj14LM iso w ∈ g2SubalgebraEnd iso := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have hskew : (1 / 2 : ℝ) • (imagEndPart iso w - adjEnd iso (imagEndPart iso w)) ∈
      skewEnd V := fun x y ↦ by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, adjEnd_eq,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right,
      real_inner_comm y (imagEndPart iso w x)]; ring
  refine ⟨(skewEnd V).sub_mem hskew
    (crossEndSubmodule_le_skewEnd iso ⟨proj7ImagVec iso w, rfl⟩), ?_⟩
  simp only [proj14LM, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    crossEndLM_apply, map_sub, map_smul, crossContract_adjEnd, crossContract_crossEnd,
    proj7ImagVec_apply, smul_sub, smul_neg, sub_neg_eq_add, smul_smul]; module

/-- Canonical projection of $w \in W$ onto $\mathfrak{g}_2 \cong \Lambda^2_{14} V$. -/
def proj14End (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] g2SubalgebraEnd iso :=
  (proj14LM iso).codRestrict (g2SubalgebraEnd iso) (proj14LM_mem iso)

theorem coe_proj14End_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    (proj14End iso w).1 =
      (1 / 2 : ℝ) • (imagEndPart iso w - LinearMap.adjoint (imagEndPart iso w)) -
        crossEnd iso (proj7ImagVec iso w) := by
  simp only [proj14End, proj14LM, LinearMap.codRestrict_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, crossEndLM_apply, adjEnd_eq]

private def proj27LM (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] (V →ₗ[ℝ] V) :=
  (1 / 2 : ℝ) • (imagEndPart iso + adjEnd iso ∘ₗ imagEndPart iso) -
    (proj1Coeff iso).smulRight (LinearMap.id : V →ₗ[ℝ] V)

private theorem proj27LM_mem (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    proj27LM iso w ∈ symmTracelessEnd V := by
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have hsym : ((1 / 2 : ℝ) • (imagEndPart iso w + adjEnd iso (imagEndPart iso w))).IsSymmetric :=
    fun x y ↦ by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
        real_inner_smul_right, inner_add_left, inner_add_right, adjEnd_eq,
        LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right,
        real_inner_comm (imagEndPart iso w y) x]; ring
  refine ⟨hsym.sub (LinearMap.IsSymmetric.id.smul (conj_trivial _)), ?_⟩
  simp only [proj27LM, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, map_sub, map_smul, map_add, adjEnd_eq,
    trace_adjoint_eq iso, trace_id_eq_seven iso, proj1Coeff_apply, smul_eq_mul]; ring

/-- Canonical projection of $w \in W$ onto $S^2_0 V \cong \mathbf{27}$. -/
def proj27End (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : octW V →ₗ[ℝ] symmTracelessEnd V :=
  (proj27LM iso).codRestrict (symmTracelessEnd V) (proj27LM_mem iso)

theorem coe_proj27End_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    (proj27End iso w).1 =
      (1 / 2 : ℝ) • (imagEndPart iso w + LinearMap.adjoint (imagEndPart iso w)) -
        proj1Coeff iso w • (LinearMap.id : V →ₗ[ℝ] V) := by
  simp only [proj27End, proj27LM, LinearMap.codRestrict_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    adjEnd_eq, proj1Coeff_apply]

theorem proj1Coeff_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    proj1Coeff iso (diagAction iso g w) = proj1Coeff iso w := by
  simp [proj1Coeff_apply, diagAction_imagEndPart, conjG2_trace]

theorem proj7ImagVec_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    proj7ImagVec iso (diagAction iso g w) = g2ActionV iso g (proj7ImagVec iso w) := by
  simp [proj7ImagVec_apply, diagAction_imagEndPart, conjG2_crossContract]

theorem proj14End_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    (proj14End iso (diagAction iso g w)).1 = conjG2 iso g (proj14End iso w).1 := by
  simp [proj14End, proj14LM, diagAction_imagEndPart, conjG2_adjEnd, proj7ImagVec_diagAction]

theorem proj27End_diagAction (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (w : octW V) :
    (proj27End iso (diagAction iso g w)).1 = conjG2 iso g (proj27End iso w).1 := by
  simp [proj27End, proj27LM, diagAction_imagEndPart, conjG2_adjEnd, proj1Coeff_diagAction]

theorem eq_sum_g2Proj (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    w = proj1Coeff iso w • tensorOfEnd iso LinearMap.id + tensorOfReal (realPart V w) +
      tensorOfEnd iso (crossEnd iso (proj7ImagVec iso w)) +
      tensorOfEnd iso (proj14End iso w).1 + tensorOfEnd iso (proj27End iso w).1 := by
  have hsum : proj1Coeff iso w • (LinearMap.id : V →ₗ[ℝ] V) + crossEnd iso (proj7ImagVec iso w) +
      (proj14End iso w).1 + (proj27End iso w).1 = imagEndPart iso w := by
    ext x; simp only [proj14End, proj27End, proj14LM, proj27LM, LinearMap.codRestrict_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      crossEndLM_apply, LinearMap.smulRight_apply]; module
  conv_lhs => rw [eq_tensorOfReal_add_tensorOfEnd iso w, ← hsum]
  simp only [tensorOfEnd_add, tensorOfEnd_smul]; abel

/-- Canonical decomposition of any $w \in W$ into its five orthogonal $G_2$-components in
$\mathbf{1} \oplus \mathbf{7}_{\mathrm{re}} \oplus \mathbf{7}_{\mathrm{im}} \oplus
\mathbf{14} \oplus \mathbf{27}$. -/
theorem w_eq_sum_g2Components (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    ∃ w₁ ∈ g2Rep1 iso, ∃ w₇r ∈ g2Rep7Real V, ∃ w₇i ∈ g2Rep7Imag iso,
      ∃ w₁₄ ∈ g2Rep14 iso, ∃ w₂₇ ∈ g2Rep27 iso,
        w = w₁ + w₇r + w₇i + w₁₄ + w₂₇ :=
  ⟨_, (mem_g2Rep1_iff iso).mpr ⟨proj1Coeff iso w, rfl⟩,
    _, mem_g2Rep7Real_iff.mpr ⟨realPart V w, rfl⟩,
    _, (mem_g2Rep7Imag_iff iso).mpr ⟨proj7ImagVec iso w, rfl⟩,
    _, (mem_g2Rep14_iff iso).mpr ⟨(proj14End iso w).1, (proj14End iso w).2, rfl⟩,
    _, (mem_g2Rep27_iff iso).mpr ⟨(proj27End iso w).1, (proj27End iso w).2, rfl⟩,
    eq_sum_g2Proj iso w⟩

theorem g2Rep_sup_eq_top (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Rep1 iso ⊔ g2Rep7Real V ⊔ g2Rep7Imag iso ⊔ g2Rep14 iso ⊔ g2Rep27 iso = ⊤ := by
  refine top_unique fun w _ ↦ ?_
  obtain ⟨w₁, h₁, w₇r, h₇r, w₇i, h₇i, w₁₄, h₁₄, w₂₇, h₂₇, rfl⟩ := w_eq_sum_g2Components iso w
  have ha : w₁ + w₇r ∈ g2Rep1 iso ⊔ g2Rep7Real V :=
    Submodule.add_mem _ (Submodule.mem_sup_left h₁) (Submodule.mem_sup_right h₇r)
  have hb : w₁ + w₇r + w₇i ∈ g2Rep1 iso ⊔ g2Rep7Real V ⊔ g2Rep7Imag iso :=
    Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right h₇i)
  have hc : w₁ + w₇r + w₇i + w₁₄ ∈ g2Rep1 iso ⊔ g2Rep7Real V ⊔ g2Rep7Imag iso ⊔ g2Rep14 iso :=
    Submodule.add_mem _ (Submodule.mem_sup_left hb) (Submodule.mem_sup_right h₁₄)
  exact Submodule.add_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right h₂₇)

/-- Indexed family of the five orthogonal $G_2$-summands of $W$. -/
def g2Summand (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Fin 5 → Submodule ℝ (octW V)
  | 0 => g2Rep1 iso | 1 => g2Rep7Real V | 2 => g2Rep7Imag iso
  | 3 => g2Rep14 iso | 4 => g2Rep27 iso

theorem g2Summand_isOrtho (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {i j : Fin 5} (hij : i ≠ j) :
    g2Summand iso i ⟂ g2Summand iso j := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hlt; decide)
  · exact (isOrtho_g2Rep7Real_g2Rep1 iso).symm
  · exact isOrtho_g2Rep1_g2Rep7Imag iso
  · exact isOrtho_g2Rep1_g2Rep14 iso
  · exact isOrtho_g2Rep1_g2Rep27 iso
  · exact isOrtho_g2Rep7Real_g2Rep7Imag iso
  · exact isOrtho_g2Rep7Real_g2Rep14 iso
  · exact isOrtho_g2Rep7Real_g2Rep27 iso
  · exact isOrtho_g2Rep7Imag_g2Rep14 iso
  · exact isOrtho_g2Rep7Imag_g2Rep27 iso
  · exact isOrtho_g2Rep14_g2Rep27 iso

theorem eq_zero_of_sum_g2Summands (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : Fin 5 → octW V}
    (hw : ∀ i, w i ∈ g2Summand iso i) (hsum : ∑ i : Fin 5, w i = 0) (i : Fin 5) : w i = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  have h0 : ⟪∑ j : Fin 5, w j, w i⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single i
    (fun j _ hji ↦ Submodule.isOrtho_iff_inner_eq.mp
      (g2Summand_isOrtho iso hji) (w j) (hw j) (w i) (hw i))
    (fun h ↦ absurd (Finset.mem_univ i) h)] at h0
  exact h0

theorem g2Rep_isInternal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    DirectSum.IsInternal (g2Summand iso) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro i; rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨hxi, hx⟩
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((iSup₂_le fun _ hj ↦ (g2Summand_isOrtho iso hj.symm).symm) hx x hxi)
  · refine le_antisymm le_top ?_
    rw [← g2Rep_sup_eq_top iso]
    exact sup_le (sup_le (sup_le (sup_le (le_iSup (g2Summand iso) 0)
      (le_iSup (g2Summand iso) 1)) (le_iSup (g2Summand iso) 2))
      (le_iSup (g2Summand iso) 3)) (le_iSup (g2Summand iso) 4)

theorem diagAction_mem_g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) {w : octW V}
    (hw : w ∈ g2Rep1 iso) : diagAction iso g w ∈ g2Rep1 iso := by
  obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp hw
  rw [map_smul, diagAction_tensorOfEnd_eq_conjG2, conjG2_id]
  exact (mem_g2Rep1_iff iso).mpr ⟨c, rfl⟩

theorem diagAction_mem_g2Rep7Real (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) {w : octW V}
    (hw : w ∈ g2Rep7Real V) : diagAction iso g w ∈ g2Rep7Real V := by
  obtain ⟨v, rfl⟩ := mem_g2Rep7Real_iff.mp hw
  rw [diagAction_tensorOfReal]; exact mem_g2Rep7Real_iff.mpr ⟨_, rfl⟩

theorem diagAction_mem_g2Rep7Imag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) {w : octW V}
    (hw : w ∈ g2Rep7Imag iso) : diagAction iso g w ∈ g2Rep7Imag iso := by
  obtain ⟨u, rfl⟩ := (mem_g2Rep7Imag_iff iso).mp hw
  rw [diagAction_tensorOfEnd_eq_conjG2, conjG2_crossEnd]
  exact (mem_g2Rep7Imag_iff iso).mpr ⟨g2ActionV iso g u, rfl⟩

theorem conjG2_mem_g2SubalgebraEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) {A : V →ₗ[ℝ] V}
    (hA : A ∈ g2SubalgebraEnd iso) : conjG2 iso g A ∈ g2SubalgebraEnd iso :=
  ⟨fun x y ↦ by rw [conjG2_inner, real_inner_comm (conjG2 iso g A y) x, conjG2_inner,
    hA.1 ((g2ActionV iso g).symm x) ((g2ActionV iso g).symm y), real_inner_comm],
   by rw [conjG2_crossContract, hA.2, map_zero]⟩

theorem diagAction_mem_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) {w : octW V}
    (hw : w ∈ g2Rep14 iso) : diagAction iso g w ∈ g2Rep14 iso := by
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep14_iff iso).mp hw
  rw [diagAction_tensorOfEnd_eq_conjG2]
  exact (mem_g2Rep14_iff iso).mpr ⟨conjG2 iso g A, conjG2_mem_g2SubalgebraEnd iso g hA, rfl⟩

theorem conjG2_mem_symmTracelessEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    {A : V →ₗ[ℝ] V} (hA : A ∈ symmTracelessEnd V) : conjG2 iso g A ∈ symmTracelessEnd V :=
  ⟨fun x y ↦ by rw [conjG2_inner, real_inner_comm (conjG2 iso g A y) x, conjG2_inner,
    hA.1 ((g2ActionV iso g).symm x) ((g2ActionV iso g).symm y), real_inner_comm],
   by rw [conjG2_trace, hA.2]⟩

theorem diagAction_mem_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) {w : octW V}
    (hw : w ∈ g2Rep27 iso) : diagAction iso g w ∈ g2Rep27 iso := by
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep27_iff iso).mp hw
  rw [diagAction_tensorOfEnd_eq_conjG2]
  exact (mem_g2Rep27_iff iso).mpr ⟨conjG2 iso g A, conjG2_mem_symmTracelessEnd iso g hA, rfl⟩

theorem diagAction_image_g2Summand (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut) (i : Fin 5) :
    diagAction iso g '' (g2Summand iso i : Set (octW V)) = g2Summand iso i := by
  have hmem (h : AlgAut) : ∀ w ∈ g2Summand iso i, diagAction iso h w ∈ g2Summand iso i := by
    intro w hw; fin_cases i
    · exact diagAction_mem_g2Rep1 iso h hw
    · exact diagAction_mem_g2Rep7Real iso h hw
    · exact diagAction_mem_g2Rep7Imag iso h hw
    · exact diagAction_mem_g2Rep14 iso h hw
    · exact diagAction_mem_g2Rep27 iso h hw
  refine Set.Subset.antisymm (fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ hmem g w hw) fun w hw ↦ ?_
  refine ⟨diagAction iso g⁻¹ w, hmem g⁻¹ w hw, ?_⟩
  rw [← diagAction_symm, LinearIsometryEquiv.apply_symm_apply]

end G2Decomposition

end Papers.arxiv_2606_08299

end
