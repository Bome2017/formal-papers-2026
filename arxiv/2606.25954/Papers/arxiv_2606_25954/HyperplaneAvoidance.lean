module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence S. Moss, Arthur Paul Pedersen,
   "Measurable Majorities Are Not Finitely Axiomatizable", arXiv:2606.25954 (v1),
   https://arxiv.org/abs/2606.25954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2606_25954.CoreConstruction
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Vector Avoiding Finitely Many Hyperplanes

Formalizes Section 6 of Lawrence S. Moss and Arthur Paul Pedersen,
*Measurable Majorities Are Not Finitely Axiomatizable* (`arXiv:2606.25954v1`), proving the
finite-union subspace avoidance lemma over infinite fields and constructing a rational zero-sum
vector orthogonal to the core set $\mathcal{C}_k$ while having nonzero inner product with every
middle-layer bipolar vector outside $L_k = \mathrm{span}_{\mathbb{Q}}(\mathcal{C}_k)$.

## Main declarations

* `Papers.arxiv_2606_25954.exists_notMem_biUnion_of_lt_top`: Finite-union avoidance lemma
  (Białynicki-Birula–Browkin–Schinzel, 1959) for proper subspaces over an infinite field.
* `Papers.arxiv_2606_25954.dotProd`: Standard Euclidean dot product on $\mathbb{Q}^W$.
* `Papers.arxiv_2606_25954.zeroSumSubspace`: Zero-sum subspace $Z_k \subset \mathbb{Q}^{W_k}$.
* `Papers.arxiv_2606_25954.coreSpan`: Rational span
  $L_k = \mathrm{span}_{\mathbb{Q}}(\mathcal{C}_k)$.
* `Papers.arxiv_2606_25954.orthComplementInZeroSum`: Orthogonal complement
  $U_k = Z_k \cap L_k^\perp$.
* `Papers.arxiv_2606_25954.exists_generic_hyperplane_avoiding_vec`: Existence of $\mathbf{u}^*_k$
  orthogonal to $\mathcal{C}_k$ and avoiding all hyperplanes orthogonal to $X_k \setminus L_k$.

## Source correspondence

* Section 6, `\label{lem:finite_union}`: `exists_notMem_biUnion_of_lt_top`
* Section 6, `\label{lem:hyperplane}`: `zeroSumSubspace`, `coreSpan`, `orthComplementInZeroSum`,
  `two_le_finrank_orthComplementInZeroSum`, `exists_generic_hyperplane_avoiding_vec`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25954

section FiniteUnion

/-- **Finite-Union Lemma** (Białynicki-Birula–Browkin–Schinzel, 1959): Over an infinite field $K$,
a vector space $V$ cannot be covered by finitely many proper linear subspaces. -/
theorem exists_notMem_biUnion_of_lt_top {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (I : Finset ι) (U : ι → Submodule K V)
    (hProper : ∀ i ∈ I, U i < ⊤) :
    ∃ v : V, ∀ i ∈ I, v ∉ U i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih fun i hi ↦ hProper i (Finset.mem_insert_of_mem hi)
    by_cases hwa : w ∈ U a
    · obtain ⟨b, _, hbNot⟩ := IsConcreteLE.exists_of_lt (hProper a (Finset.mem_insert_self a s))
      have hSubsingleton : ∀ i ∈ insert a s,
          Set.Subsingleton {t : K | w + t • b ∈ U i} := by
        intro i hi t₁ ht₁ t₂ ht₂
        by_contra hne
        have hDiff : (t₁ - t₂) • b ∈ U i := by
          have hSub : (w + t₁ • b) - (w + t₂ • b) ∈ U i := (U i).sub_mem ht₁ ht₂
          have hEq : (w + t₁ • b) - (w + t₂ • b) = (t₁ - t₂) • b := by
            rw [sub_smul]
            abel
          rwa [hEq] at hSub
        have hInv : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • b) ∈ U i := (U i).smul_mem _ hDiff
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hInv
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hbNot hInv
        · have hwMem : w ∈ U i := by
            have hSub : (w + t₁ • b) - t₁ • b ∈ U i :=
              (U i).sub_mem ht₁ ((U i).smul_mem t₁ hInv)
            simpa using hSub
          exact hw i his hwMem
      have hFin : (⋃ i ∈ insert a s, {t : K | w + t • b ∈ U i}).Finite :=
        (insert a s).finite_toSet.biUnion fun i hi ↦ (hSubsingleton i hi).finite
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hFin).nonempty
      rw [Set.mem_sdiff] at ht
      refine ⟨w + t • b, fun i hi ↦ ?_⟩
      intro hmem
      apply ht.2
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨i, hi, hmem⟩
    · refine ⟨w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hwa
      · exact hw i his

end FiniteUnion

section HyperplaneAvoidance

/-- Standard dot product $\mathbf{u} \cdot \mathbf{x} = \sum_{v \in W} \mathbf{u}(v)\mathbf{x}(v)$
on $\mathbb{Q}^W$. -/
def dotProd {W : Type*} [Fintype W] (u x : W → ℚ) : ℚ :=
  ∑ v : W, u v * x v

theorem dotProd_add_left {W : Type*} [Fintype W] (u₁ u₂ x : W → ℚ) :
    dotProd (u₁ + u₂) x = dotProd u₁ x + dotProd u₂ x := by
  simp [dotProd, add_mul, Finset.sum_add_distrib]

theorem dotProd_add_right {W : Type*} [Fintype W] (u x₁ x₂ : W → ℚ) :
    dotProd u (x₁ + x₂) = dotProd u x₁ + dotProd u x₂ := by
  simp [dotProd, mul_add, Finset.sum_add_distrib]

theorem dotProd_smul_left {W : Type*} [Fintype W] (c : ℚ) (u x : W → ℚ) :
    dotProd (c • u) x = c * dotProd u x := by
  simp [dotProd, mul_assoc, Finset.mul_sum]

theorem dotProd_smul_right {W : Type*} [Fintype W] (c : ℚ) (u x : W → ℚ) :
    dotProd u (c • x) = c * dotProd u x := by
  simp [dotProd, mul_left_comm, Finset.mul_sum]

theorem dotProd_neg_right {W : Type*} [Fintype W] (u x : W → ℚ) :
    dotProd u (-x) = -dotProd u x := by
  simp [dotProd]

theorem dotProd_comm {W : Type*} [Fintype W] (u x : W → ℚ) :
    dotProd u x = dotProd x u := by
  simp only [dotProd, mul_comm]

theorem dotProd_zero_right {W : Type*} [Fintype W] (u : W → ℚ) :
    dotProd u 0 = 0 := by
  simp [dotProd]

theorem dotProd_sum_right {W ι : Type*} [Fintype W] (u : W → ℚ) (s : Finset ι)
    (f : ι → W → ℚ) :
    dotProd u (∑ i ∈ s, f i) = ∑ i ∈ s, dotProd u (f i) := by
  simp only [dotProd, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem dotProd_self_eq_zero_iff {W : Type*} [Fintype W] (u : W → ℚ) :
    dotProd u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext v
    have hNonneg : ∀ w ∈ (Finset.univ : Finset W), 0 ≤ u w * u w :=
      fun w _ ↦ mul_self_nonneg (u w)
    have hv := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp h v (Finset.mem_univ v)
    exact mul_self_eq_zero.mp hv
  · rintro rfl
    simp [dotProd]

private def orthSubspace {W : Type*} [Fintype W] (S : Submodule ℚ (W → ℚ)) :
    Submodule ℚ (W → ℚ) where
  carrier := {u : W → ℚ | ∀ w ∈ S, dotProd u w = 0}
  zero_mem' w _ := by simp [dotProd]
  add_mem' {u₁ u₂} h₁ h₂ w hw := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [dotProd_add_left, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' c {u} hu w hw := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [dotProd_smul_left, hu w hw, mul_zero]

private lemma inf_orthSubspace_eq_bot {W : Type*} [Fintype W] (S : Submodule ℚ (W → ℚ)) :
    S ⊓ orthSubspace S = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  exact (dotProd_self_eq_zero_iff u).mp (hu.2 u hu.1)

private lemma sup_orthSubspace_eq_top {W : Type*} [Fintype W] (S : Submodule ℚ (W → ℚ)) :
    S ⊔ orthSubspace S = ⊤ := by
  let f : (W → ℚ) →ₗ[ℚ] (S →ₗ[ℚ] ℚ) :=
    { toFun := fun u ↦
        { toFun := fun w ↦ dotProd u w.1
          map_add' := fun w₁ w₂ ↦ dotProd_add_right u w₁.1 w₂.1
          map_smul' := fun c w ↦ by simp [dotProd_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext w; exact dotProd_add_left u₁ u₂ w.1
      map_smul' := fun c u ↦ by ext w; simp [dotProd_smul_left] }
  have hKer : LinearMap.ker f = orthSubspace S := by
    ext u
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Subtype.forall, orthSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, f]
  have hRN := LinearMap.finrank_range_add_finrank_ker f
  rw [hKer] at hRN
  have hRangeLe : Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ S := by
    calc Module.finrank ℚ (LinearMap.range f)
        ≤ Module.finrank ℚ (S →ₗ[ℚ] ℚ) := Submodule.finrank_le _
      _ = Module.finrank ℚ S := Subspace.dual_finrank_eq
  have hSupInf := Submodule.finrank_sup_add_finrank_inf_eq S (orthSubspace S)
  rw [inf_orthSubspace_eq_bot, finrank_bot, add_zero] at hSupInf
  have hTopLe : Module.finrank ℚ (W → ℚ) ≤ Module.finrank ℚ ↥(S ⊔ orthSubspace S) := by
    omega
  have hLeTop : Module.finrank ℚ ↥(S ⊔ orthSubspace S) ≤ Module.finrank ℚ (W → ℚ) :=
    Submodule.finrank_le _
  exact Submodule.eq_top_of_finrank_eq (le_antisymm hLeTop hTopLe)

private lemma mem_of_mem_orthSubspace_orthSubspace {W : Type*} [Fintype W]
    (S : Submodule ℚ (W → ℚ)) {x : W → ℚ} (hx : x ∈ orthSubspace (orthSubspace S)) :
    x ∈ S := by
  have hMemTop : x ∈ S ⊔ orthSubspace S := by
    rw [sup_orthSubspace_eq_top]
    trivial
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hMemTop
  have h1 : dotProd (w + u) u = 0 := hx u hu
  have h2 : dotProd u w = 0 := hu w hw
  rw [dotProd_comm] at h2
  rw [dotProd_add_left, h2, zero_add] at h1
  have huZero : u = 0 := (dotProd_self_eq_zero_iff u).mp h1
  simpa [huZero] using hw

private def coordSumLin (W : Type*) [Fintype W] : (W → ℚ) →ₗ[ℚ] ℚ where
  toFun u := ∑ v : W, u v
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [← Finset.mul_sum]

/-- The subspace $Z_k = \{\mathbf{u} \in \mathbb{Q}^{W_k} : \sum_{v \in W_k} \mathbf{u}(v) = 0\}$
of zero-sum rational vectors on $W_k$. -/
def zeroSumSubspace (k : ℕ) : Submodule ℚ (Voter k → ℚ) :=
  LinearMap.ker (coordSumLin (Voter k))

@[simp]
theorem mem_zeroSumSubspace_iff (k : ℕ) (u : Voter k → ℚ) :
    u ∈ zeroSumSubspace k ↔ ∑ v : Voter k, u v = 0 :=
  Iff.rfl

/-- The rational linear span $L_k = \mathrm{span}_{\mathbb{Q}}(\mathcal{C}_k)$ of the core
vectors. -/
@[expose] noncomputable def coreSpan (k : ℕ) : Submodule ℚ (Voter k → ℚ) :=
  Submodule.span ℚ (coreSet k)

theorem coe_coreSpan (k : ℕ) :
    (coreSpan k : Set (Voter k → ℚ)) = Submodule.span ℚ (coreSet k) :=
  rfl

theorem coreSpan_le_zeroSumSubspace (k : ℕ) :
    coreSpan k ≤ zeroSumSubspace k := by
  rw [coreSpan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact (coreVec_mem_middleLayerBipolar k j).2

/-- The orthogonal complement $U_k = Z_k \cap L_k^\perp$ of $L_k$ inside $Z_k$. -/
noncomputable def orthComplementInZeroSum (k : ℕ) : Submodule ℚ (Voter k → ℚ) :=
  zeroSumSubspace k ⊓ orthSubspace (coreSpan k)

theorem mem_orthComplementInZeroSum_iff (k : ℕ) (u : Voter k → ℚ) :
    u ∈ orthComplementInZeroSum k ↔
      (∑ v : Voter k, u v = 0) ∧ ∀ j : Fin (2 * k + 2), dotProd u (coreVec k j) = 0 := by
  rw [orthComplementInZeroSum, Submodule.mem_inf, mem_zeroSumSubspace_iff]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ h (coreVec k j) (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  intro h w hw
  induction hw using Submodule.span_induction with
  | mem _ hj =>
    obtain ⟨j, rfl⟩ := hj
    exact h j
  | zero => simp [dotProd]
  | add x y _ _ ihx ihy => rw [dotProd_add_right, ihx, ihy, add_zero]
  | smul c x _ ih => rw [dotProd_smul_right, ih, mul_zero]

theorem mem_coreSpan_of_orth_orthComplement {k : ℕ} (hk : 1 ≤ k) {x : Voter k → ℚ}
    (hxZero : x ∈ zeroSumSubspace k)
    (hxOrth : ∀ u ∈ orthComplementInZeroSum k, dotProd u x = 0) :
    x ∈ coreSpan k := by
  apply mem_of_mem_orthSubspace_orthSubspace (coreSpan k)
  intro u hu
  have hCardPos : (0 : ℚ) < (Fintype.card (Voter k) : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 6) (six_le_card_voter hk)
  let c : ℚ := (∑ v : Voter k, u v) / (Fintype.card (Voter k) : ℚ)
  let u₀ : Voter k → ℚ := u - c • (1 : Voter k → ℚ)
  have hu₀Sum : ∑ v : Voter k, u₀ v = 0 := by
    simp only [u₀, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    rw [mul_div_cancel₀ _ (ne_of_gt hCardPos), sub_self]
  have hu₀Orth : u₀ ∈ orthComplementInZeroSum k := by
    rw [mem_orthComplementInZeroSum_iff]
    refine ⟨hu₀Sum, fun j ↦ ?_⟩
    have h1 : dotProd u (coreVec k j) = 0 := hu (coreVec k j) (Submodule.subset_span ⟨j, rfl⟩)
    have h2 : dotProd (1 : Voter k → ℚ) (coreVec k j) = 0 := by
      simpa [dotProd] using (coreVec_mem_middleLayerBipolar k j).2
    have hSub : dotProd (u - c • (1 : Voter k → ℚ)) (coreVec k j) =
        dotProd u (coreVec k j) - c * dotProd (1 : Voter k → ℚ) (coreVec k j) := by
      simp [dotProd, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [u₀]
    rw [hSub, h1, h2, mul_zero, sub_zero]
  have hDotU₀ : dotProd u₀ x = 0 := hxOrth u₀ hu₀Orth
  have hxSum : ∑ v : Voter k, x v = 0 := (mem_zeroSumSubspace_iff k x).mp hxZero
  have hDotOne : dotProd (1 : Voter k → ℚ) x = 0 := by
    simpa [dotProd] using hxSum
  have hDecomp : dotProd u x = dotProd u₀ x + c * dotProd (1 : Voter k → ℚ) x := by
    simp [u₀, dotProd, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [dotProd_comm, hDecomp, hDotU₀, hDotOne, mul_zero, add_zero]

private lemma linear_bound_le_central_choose {k : ℕ} (hk : 1 ≤ k) :
    2 * k + 4 ≤ (2 * k + 2).choose (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := by omega
    have hExpand : (2 * (m + 1) + 2).choose (m + 2) =
        2 * (2 * m + 2).choose (m + 1) + 2 * (2 * m + 2).choose m := by
      rw [h1, Nat.choose_succ_succ (2 * m + 3) (m + 1),
        Nat.choose_succ_succ (2 * m + 2) m, Nat.choose_succ_succ (2 * m + 2) (m + 1)]
      dsimp only [Nat.succ_eq_add_one]
      have hSymm : (2 * m + 2).choose (m + 2) = (2 * m + 2).choose m := by
        have h := Nat.choose_symm (n := 2 * m + 2) (k := m) (by omega)
        have hSub : 2 * m + 2 - m = m + 2 := by omega
        rwa [hSub] at h
      rw [hSymm]
      omega
    have hPos : 1 ≤ (2 * m + 2).choose m := Nat.choose_pos (by omega)
    have hGoalEq : m + 1 + 1 = m + 2 := by omega
    rw [hGoalEq]
    omega

/-- Dimension lower bound $\dim_{\mathbb{Q}}(U_k) \ge \binom{2k+2}{k+1} - 2k - 2 \ge 2$ for
$k \ge 1$. -/
theorem two_le_finrank_orthComplementInZeroSum {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ Module.finrank ℚ (orthComplementInZeroSum k) := by
  have hRangeSum : LinearMap.range (coordSumLin (Voter k)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hNonempty : Nonempty (Voter k) :=
      Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by omega : 0 < 6) (six_le_card_voter hk))
    obtain ⟨v₀⟩ := hNonempty
    refine ⟨Pi.single v₀ q, ?_⟩
    simp [coordSumLin]
  have hRNSum := LinearMap.finrank_range_add_finrank_ker (coordSumLin (Voter k))
  change Module.finrank ℚ (LinearMap.range (coordSumLin (Voter k))) +
      Module.finrank ℚ (zeroSumSubspace k) = Module.finrank ℚ (Voter k → ℚ) at hRNSum
  rw [hRangeSum, finrank_top, Module.finrank_self, Module.finrank_pi, card_voter] at hRNSum
  let j₀ : Fin (2 * k + 2) := ⟨0, by omega⟩
  let evalCore : zeroSumSubspace k →ₗ[ℚ] (Fin (2 * k + 1) → ℚ) :=
    { toFun := fun u i ↦ dotProd u.1 (coreVec k (j₀.succAbove i))
      map_add' := fun u₁ u₂ ↦ by ext i; exact dotProd_add_left u₁.1 u₂.1 _
      map_smul' := fun c u ↦ by ext i; simp [dotProd_smul_left] }
  have hKerCore : LinearMap.ker evalCore =
      Submodule.comap (zeroSumSubspace k).subtype (orthComplementInZeroSum k) := by
    ext ⟨u, hu⟩
    have huSum : ∑ v : Voter k, u v = 0 := (mem_zeroSumSubspace_iff k u).mp hu
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      mem_orthComplementInZeroSum_iff, huSum, true_and, LinearMap.coe_mk, AddHom.coe_mk,
      funext_iff, Pi.zero_apply, evalCore]
    refine ⟨fun h j ↦ ?_, fun h i ↦ h (j₀.succAbove i)⟩
    by_cases hj : j = j₀
    · subst hj
      have hSumCore := sum_coreVec_eq_zero k
      have hSplit := Fin.sum_univ_succAbove (fun a ↦ dotProd u (coreVec k a)) j₀
      have hTot : ∑ a : Fin (2 * k + 2), dotProd u (coreVec k a) = 0 := by
        have hMove : ∑ a : Fin (2 * k + 2), dotProd u (coreVec k a) =
            dotProd u (∑ a : Fin (2 * k + 2), coreVec k a) := by
          simp only [dotProd, Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hMove, hSumCore]
        simp [dotProd]
      have hRest : ∑ i : Fin (2 * k + 1), dotProd u (coreVec k (j₀.succAbove i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ h i
      linarith
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact h i
  have hRNCore := LinearMap.finrank_range_add_finrank_ker evalCore
  rw [hKerCore] at hRNCore
  have hRangeLe : Module.finrank ℚ (LinearMap.range evalCore) ≤ 2 * k + 1 := by
    calc Module.finrank ℚ (LinearMap.range evalCore)
        ≤ Module.finrank ℚ (Fin (2 * k + 1) → ℚ) := Submodule.finrank_le _
      _ = 2 * k + 1 := by simp
  have hMapEq :
      (Submodule.comap (zeroSumSubspace k).subtype (orthComplementInZeroSum k)).map
        (zeroSumSubspace k).subtype = orthComplementInZeroSum k := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]
    intro u hu
    exact ((mem_orthComplementInZeroSum_iff k u).mp hu).1
  have hFinrankEq :
      Module.finrank ℚ (Submodule.comap (zeroSumSubspace k).subtype (orthComplementInZeroSum k)) =
        Module.finrank ℚ (orthComplementInZeroSum k) := by
    conv_rhs => rw [← hMapEq]
    exact (Submodule.finrank_map_subtype_eq _ _).symm
  rw [hFinrankEq] at hRNCore
  have hBinom := linear_bound_le_central_choose hk
  omega

/-- **Generic Vector Avoiding Finitely Many Hyperplanes**: For every
$k \ge 1$, there exists $\mathbf{u}^*_k \in \mathbb{Q}^{W_k}$ whose coordinates sum to zero, which
is orthogonal to every core vector $\mathbf{y}_{k,j}$, and which satisfies
$\mathbf{u}^*_k \cdot \mathbf{x} \ne 0$ for all $\mathbf{x} \in X_k \setminus L_k$. -/
theorem exists_generic_hyperplane_avoiding_vec {k : ℕ} (hk : 1 ≤ k) :
    ∃ uStar : Voter k → ℚ,
      (∑ v : Voter k, uStar v = 0) ∧
      (∀ j : Fin (2 * k + 2), dotProd uStar (coreVec k j) = 0) ∧
      (∀ x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)),
        dotProd uStar x ≠ 0) := by
  classical
  let allBipolar : Finset (Voter k → ℚ) :=
    Finset.univ.image fun A : Finset (Voter k) ↦ bipolarVec A
  let badSet : Finset (Voter k → ℚ) :=
    allBipolar.filter fun x ↦ x ∈ middleLayerBipolar (Voter k) ∧ x ∉ coreSpan k
  have hMemBad : ∀ x : Voter k → ℚ,
      x ∈ middleLayerBipolar (Voter k) \ (coreSpan k : Set (Voter k → ℚ)) → x ∈ badSet := by
    intro x hx
    rw [Set.mem_sdiff, SetLike.mem_coe] at hx
    simp only [badSet, Finset.mem_filter, allBipolar, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨Finset.univ.filter fun v : Voter k ↦ x v = 1, ?_⟩, hx.1, hx.2⟩
    ext v
    rcases hx.1.1 v with h1 | h2
    · simp [h1]
    · have hne : ¬ (x v = 1) := by
        rw [h2]
        norm_num
      have hnot : v ∉ Finset.univ.filter (fun v : Voter k ↦ x v = 1) := by simp [hne]
      rw [bipolarVec_apply_of_notMem hnot, h2]
  let dotLin : (Voter k → ℚ) → orthComplementInZeroSum k →ₗ[ℚ] ℚ :=
    fun x ↦
      { toFun := fun u ↦ dotProd u.1 x
        map_add' := fun u₁ u₂ ↦ dotProd_add_left u₁.1 u₂.1 x
        map_smul' := fun c u ↦ by simp [dotProd_smul_left] }
  let hyp : (Voter k → ℚ) → Submodule ℚ (orthComplementInZeroSum k) :=
    fun x ↦ LinearMap.ker (dotLin x)
  have hProper : ∀ x ∈ badSet, hyp x < ⊤ := by
    intro x hx
    simp only [badSet, Finset.mem_filter] at hx
    rw [lt_top_iff_ne_top]
    intro hTop
    have hxZero : x ∈ zeroSumSubspace k := (mem_zeroSumSubspace_iff k x).mpr hx.2.1.2
    have hxSpan : x ∈ coreSpan k := by
      apply mem_coreSpan_of_orth_orthComplement hk hxZero
      intro u hu
      have hMemTop : (⟨u, hu⟩ : orthComplementInZeroSum k) ∈ hyp x := by
        rw [hTop]
        trivial
      exact hMemTop
    exact hx.2.2 hxSpan
  obtain ⟨⟨uStar, huStar⟩, huAvoid⟩ := exists_notMem_biUnion_of_lt_top badSet hyp hProper
  rw [mem_orthComplementInZeroSum_iff] at huStar
  refine ⟨uStar, huStar.1, huStar.2, fun x hx ↦ ?_⟩
  exact huAvoid x (hMemBad x hx)

end HyperplaneAvoidance

end Papers.arxiv_2606_25954
