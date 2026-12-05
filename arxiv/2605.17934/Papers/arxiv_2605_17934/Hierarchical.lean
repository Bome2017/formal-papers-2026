module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Holomorph.Basic
public import Papers.arxiv_2605_17934.Coverage
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Hierarchical Models and the Nested Symmetric Group

Formalization of Example A.1 (nested symmetric group $(S_n)^K \rtimes S_K$, orbit-stabilizer,
and reversed-composition note in (A.2)) and Sections 4.2.1–4.2.2 (two-layer hierarchical setup with
random cluster sizes, eq. (4.3) weighted pinball reduction, near-conditional coverage for equal and
heterogeneous cluster sizes) from Shen and Yu, *Conditional Predictive Inference for General
Structured Data with Group Symmetries* (`arXiv:2605.17934v1`), under standard Lean axioms. For
Section 4.2.3 (cluster randomized trials), see `Papers.arxiv_2605_17934.CRT` and `CRTExamples`.

## Main declarations

* `NestedSymGroup`, `card_nestedSymGroup`, `nestedPermAction`, `nestedPermMulAction`,
  `nestedPermAction_reversed_not_mulAction`, `lastClusterLastProj_stabilizer_iff`,
  `ncard_funcOrbit_lastClusterLastProj`: Example A.1 wreath-product action and $|O_F| = K n$.
* `ClusterData`, `HierarchicalData`, `IsWithinClusterExchangeable`,
  `IsBetweenClusterExchangeable`, `HasIndependentClusterSizes`,
  `hasIndependentClusterSizes_distInvariant`: variable-length clusters and Assumptions 4.1–4.3.
* `hierarchical_fiber_sum_eq`, `hierarchicalWeightedObj`,
  `hierarchical_orbit_obj_eq_weightedObj`, `hierarchical_supervised_near_conditional_coverage`,
  `hierarchicalDataWeightedObj`, `hierarchical_heterogeneous_near_conditional_coverage`,
  `exists_heterogeneous_fixedSize_counterexample`,
  `exists_hierarchical_supervised_joint_witness`: exact reduction (4.3) and coverage bounds.

## Source correspondence

* Appendix A, Example A.1 (`appendix.tex:39-70`).
* Sections 4.2.1–4.2.2 (`examples.tex:99-179`).
* Section 4.2.3 (`examples.tex:181-231`): formalized in
  `Papers.arxiv_2605_17934.CRT` and `Papers.arxiv_2605_17934.CRTExamples`.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Example A.1 — Nested Symmetric Group `(S_n)^K ⋊ S_K` -/

/-- The nested symmetric group $(S_n)^K \rtimes S_K$ via `TauCeti.WreathProduct`. -/
abbrev NestedSymGroup (K n : ℕ) : Type := TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin K)

theorem nestedSymGroup_mul_left {K n : ℕ} (g₁ g₂ : NestedSymGroup K n) (i : Fin K) :
    (g₁ * g₂).left i = g₁.left i * g₂.left (g₁.right⁻¹ i) := by
  simp [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def]

theorem nestedSymGroup_mul_right {K n : ℕ} (g₁ g₂ : NestedSymGroup K n) :
    (g₁ * g₂).right = g₁.right * g₂.right := SemidirectProduct.mul_right g₁ g₂

theorem nestedSymGroup_one_left {K n : ℕ} (i : Fin K) :
    (1 : NestedSymGroup K n).left i = 1 := by simp

theorem nestedSymGroup_one_right {K n : ℕ} :
    (1 : NestedSymGroup K n).right = 1 := SemidirectProduct.one_right

theorem nestedSymGroup_inv_left {K n : ℕ} (g : NestedSymGroup K n) (i : Fin K) :
    g⁻¹.left i = (g.left (g.right i))⁻¹ := by
  simp [TauCeti.PermutationWreathProduct.inv_left, Equiv.Perm.smul_def]

theorem nestedSymGroup_inv_right {K n : ℕ} (g : NestedSymGroup K n) :
    g⁻¹.right = g.right⁻¹ := SemidirectProduct.inv_right g

/-- Cardinality of the nested symmetric group: `|(S_n)^K ⋊ S_K| = (n!)^K * K!`. -/
theorem card_nestedSymGroup (K n : ℕ) :
    Fintype.card (NestedSymGroup K n) = n.factorial ^ K * K.factorial := by
  rw [SemidirectProduct.card_fintype, Fintype.card_fun, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]

/-- Left action of `NestedSymGroup K n` on `Fin K → Fin n → Z₀`: permute clusters by `g.right`,
then permute within each cluster `i` by `g.left i`. -/
def nestedPermAction {K n : ℕ} {Z₀ : Type*} (g : NestedSymGroup K n)
    (z : Fin K → Fin n → Z₀) : Fin K → Fin n → Z₀ :=
  fun i j ↦ z (g.right⁻¹ i) ((g.left i)⁻¹ j)

theorem nestedPermAction_def {K n : ℕ} {Z₀ : Type*} (g : NestedSymGroup K n)
    (z : Fin K → Fin n → Z₀) :
    nestedPermAction g z = fun i j ↦ z (g.right⁻¹ i) ((g.left i)⁻¹ j) := by
  unfold nestedPermAction; rfl

@[simp, grind =] theorem nestedPermAction_apply {K n : ℕ} {Z₀ : Type*} (g : NestedSymGroup K n)
    (z : Fin K → Fin n → Z₀) (i : Fin K) (j : Fin n) :
    nestedPermAction g z i j = z (g.right⁻¹ i) ((g.left i)⁻¹ j) := by
  unfold nestedPermAction; rfl

theorem nestedPermAction_eq_comp {K n : ℕ} {Z₀ : Type*} (g : NestedSymGroup K n)
    (z : Fin K → Fin n → Z₀) :
    nestedPermAction g z = fun i ↦ permAction (g.left i) (permAction g.right z i) := by
  ext i j; simp

@[simp, grind =] theorem nestedPermAction_one {K n : ℕ} {Z₀ : Type*} (z : Fin K → Fin n → Z₀) :
    nestedPermAction (1 : NestedSymGroup K n) z = z := by ext i j; simp

theorem nestedPermAction_mul {K n : ℕ} {Z₀ : Type*} (g₁ g₂ : NestedSymGroup K n)
    (z : Fin K → Fin n → Z₀) :
    nestedPermAction (g₁ * g₂) z = nestedPermAction g₁ (nestedPermAction g₂ z) := by
  ext i j
  simp [nestedPermAction_apply, mul_inv_rev]

@[simp, grind =] theorem nestedPermAction_inv_self {K n : ℕ} {Z₀ : Type*}
    (g : NestedSymGroup K n) (z : Fin K → Fin n → Z₀) :
    nestedPermAction g⁻¹ (nestedPermAction g z) = z := by
  rw [← nestedPermAction_mul, inv_mul_cancel, nestedPermAction_one]

@[simp, grind =] theorem nestedPermAction_self_inv {K n : ℕ} {Z₀ : Type*}
    (g : NestedSymGroup K n) (z : Fin K → Fin n → Z₀) :
    nestedPermAction g (nestedPermAction g⁻¹ z) = z := by
  rw [← nestedPermAction_mul, mul_inv_cancel, nestedPermAction_one]

/-- The `MulAction` structure on `Fin K → Fin n → Z₀` induced by `nestedPermAction`. -/
@[instance_reducible]
def nestedPermMulAction (K n : ℕ) (Z₀ : Type*) :
    MulAction (NestedSymGroup K n) (Fin K → Fin n → Z₀) where
  smul := nestedPermAction; one_smul := nestedPermAction_one; mul_smul := nestedPermAction_mul

@[simp, grind =] theorem nestedPermMulAction_smul {K n : ℕ} {Z₀ : Type*}
    (g : NestedSymGroup K n) (z : Fin K → Fin n → Z₀) :
    @HSMul.hSMul (NestedSymGroup K n) (Fin K → Fin n → Z₀) (Fin K → Fin n → Z₀)
      (@instHSMul _ _ (nestedPermMulAction K n Z₀).toSMul) g z = nestedPermAction g z := by
  unfold nestedPermMulAction HSMul.hSMul instHSMul SMul.smul; rfl

theorem measurable_nestedPermAction {K n : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (g : NestedSymGroup K n) :
    Measurable (nestedPermAction g : (Fin K → Fin n → Z₀) → Fin K → Fin n → Z₀) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply ((g.left i)⁻¹ j)).comp (measurable_pi_apply (g.right⁻¹ i))

/-- `nestedPermAction` is faithful whenever `0 < n` and `Z₀` is nontrivial. -/
theorem faithful_nestedPermAction {K n : ℕ} {Z₀ : Type*} (hn : 0 < n) [Nontrivial Z₀] :
    Function.Injective (nestedPermAction (K := K) (n := n) (Z₀ := Z₀)) := by
  classical
  intro g₁ g₂ h; obtain ⟨a, b, hab⟩ := exists_pair_ne Z₀
  refine SemidirectProduct.ext (funext fun i ↦ inv_injective <| Equiv.ext fun j ↦ ?_)
      (inv_injective <| Equiv.ext fun i ↦ ?_) <;> by_contra hne
  · have hz := congr_fun (congr_fun (congr_fun h
      (fun _ l ↦ if l = (g₁.left i)⁻¹ j then a else b)) i) j
    simp only [nestedPermAction_apply, ite_true] at hz
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hne] at hz
    exact hab hz
  · have hz := congr_fun (congr_fun (congr_fun h
      (fun k _ ↦ if k = g₁.right⁻¹ i then a else b)) i) ⟨0, hn⟩
    simp only [nestedPermAction_apply, ite_true] at hz
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hne] at hz
    exact hab hz

/-- Reversed composition from equation (A.2) does
not satisfy `ρ (g₁ * g₂) = ρ g₁ ∘ ρ g₂` for `K = 2, n = 2` and the group law in item (ii). -/
theorem nestedPermAction_reversed_not_mulAction {Z₀ : Type*} [Nontrivial Z₀] :
    let revAction : NestedSymGroup 2 2 → (Fin 2 → Fin 2 → Z₀) → Fin 2 → Fin 2 → Z₀ :=
      fun g z ↦ permAction g.right (fun k ↦ permAction (g.left k) (z k))
    ∃ (g₁ g₂ : NestedSymGroup 2 2) (z : Fin 2 → Fin 2 → Z₀),
      revAction (g₁ * g₂) z ≠ revAction g₁ (revAction g₂ z) := by
  intro revAction; obtain ⟨a, b, hab⟩ := exists_pair_ne Z₀
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let g₁ : NestedSymGroup 2 2 := ⟨fun _ ↦ 1, s⟩
  let g₂ : NestedSymGroup 2 2 := ⟨fun k ↦ if k = 0 then s else 1, 1⟩
  let z : Fin 2 → Fin 2 → Z₀ := fun _ j ↦ if j = 0 then a else b
  refine ⟨g₁, g₂, z, fun h ↦ ?_⟩
  have hs0 : s⁻¹ 0 = (1 : Fin 2) := by decide
  have hs1 : s⁻¹ 1 = (0 : Fin 2) := by decide
  have hL : revAction (g₁ * g₂) z 1 0 = a := by
    dsimp [revAction]; rw [permAction_apply, show g₁.right * g₂.right = s from by simp [g₁, g₂],
      hs1, permAction_apply]; simp [g₁, g₂, Equiv.Perm.smul_def, hs0, z]
  have hR : revAction g₁ (revAction g₂ z) 1 0 = b := by
    dsimp [revAction]; simp [g₁, g₂, hs0, hs1, z]
  exact hab (hL.symm.trans ((congr_fun (congr_fun h 1) 0).trans hR))

section OrbitStabilizer

attribute [local instance] nestedPermMulAction

/-- The projection extracting the last point in the last cluster. -/
def lastClusterLastProj (K n : ℕ) {Z₀ : Type*} (z : Fin (K + 1) → Fin (n + 1) → Z₀) : Z₀ :=
  z (Fin.last K) (Fin.last n)

theorem lastClusterLastProj_def (K n : ℕ) {Z₀ : Type*} (z : Fin (K + 1) → Fin (n + 1) → Z₀) :
    lastClusterLastProj K n z = z (Fin.last K) (Fin.last n) := by rw [lastClusterLastProj]

@[simp, grind =] theorem lastClusterLastProj_apply (K n : ℕ) {Z₀ : Type*}
    (z : Fin (K + 1) → Fin (n + 1) → Z₀) :
    lastClusterLastProj K n z = z (Fin.last K) (Fin.last n) := by rw [lastClusterLastProj]

/-- Characterization of the stabilizer of `lastClusterLastProj K n` (Example A.1). -/
theorem lastClusterLastProj_stabilizer_iff {K n : ℕ} {Z₀ : Type*} [Nontrivial Z₀]
    (g : NestedSymGroup (K + 1) (n + 1)) :
    g ∈ funcStabilizer (NestedSymGroup (K + 1) (n + 1)) (lastClusterLastProj K n (Z₀ := Z₀)) ↔
      g.right (Fin.last K) = Fin.last K ∧ g.left (Fin.last K) (Fin.last n) = Fin.last n := by
  rw [mem_funcStabilizer_iff_forall]; constructor
  · intro h; obtain ⟨a, b, hab⟩ := exists_pair_ne Z₀; classical
    have hinv_k : g.right⁻¹ (Fin.last K) = Fin.last K := by
      by_contra hne; have hz := h (fun k _ ↦ if k = Fin.last K then a else b)
      simp only [nestedPermMulAction_smul, lastClusterLastProj_apply, nestedPermAction_apply,
        ite_true] at hz; exact hab ((ite_eq_right_iff.mpr fun hc ↦ absurd hc hne) ▸ hz).symm
    have hinv_n : (g.left (Fin.last K))⁻¹ (Fin.last n) = Fin.last n := by
      by_contra hne; have hz := h (fun _ j ↦ if j = Fin.last n then a else b)
      simp only [nestedPermMulAction_smul, lastClusterLastProj_apply, nestedPermAction_apply,
        ite_true] at hz; exact hab ((ite_eq_right_iff.mpr fun hc ↦ absurd hc hne) ▸ hz).symm
    exact ⟨by simpa using (congr_arg g.right hinv_k).symm,
      by simpa using (congr_arg (g.left (Fin.last K)) hinv_n).symm⟩
  · rintro ⟨hk, hn⟩ z
    simp [show g.right⁻¹ (Fin.last K) = Fin.last K by
        simpa [eq_comm] using congr_arg (⇑g.right⁻¹) hk,
      show (g.left (Fin.last K))⁻¹ (Fin.last n) = Fin.last n by
        simpa [eq_comm] using congr_arg (⇑(g.left (Fin.last K))⁻¹) hn]

private noncomputable def funcStabilizerLastClusterEquiv (K n : ℕ) {Z₀ : Type*} [Nontrivial Z₀] :
    funcStabilizer (NestedSymGroup (K + 1) (n + 1)) (lastClusterLastProj K n (Z₀ := Z₀)) ≃
      (Fin K → Equiv.Perm (Fin (n + 1))) ×
        {σ : Equiv.Perm (Fin (n + 1)) // σ (Fin.last n) = Fin.last n} ×
        {π : Equiv.Perm (Fin (K + 1)) // π (Fin.last K) = Fin.last K} where
  toFun g := (fun i ↦ g.1.left i.castSucc,
    ⟨g.1.left (Fin.last K), ((lastClusterLastProj_stabilizer_iff g.1).mp g.2).2⟩,
    ⟨g.1.right, ((lastClusterLastProj_stabilizer_iff g.1).mp g.2).1⟩)
  invFun p := ⟨⟨Fin.snoc p.1 p.2.1.1, p.2.2.1⟩,
    (lastClusterLastProj_stabilizer_iff _).mpr ⟨p.2.2.2, by simp [p.2.1.2]⟩⟩
  left_inv g := Subtype.ext (SemidirectProduct.ext
    (funext (Fin.lastCases (by simp) fun _ ↦ by simp)) rfl)
  right_inv p := by ext <;> simp

/-- Cardinality of the stabilizer of `lastClusterLastProj K n` via `Nat.card`. -/
theorem natCard_funcStabilizer_lastClusterLastProj (K n : ℕ) {Z₀ : Type*} [Nontrivial Z₀] :
    Nat.card (funcStabilizer (NestedSymGroup (K + 1) (n + 1))
        (lastClusterLastProj K n (Z₀ := Z₀))) =
      ((n + 1).factorial) ^ K * n.factorial * K.factorial := by
  classical
  rw [Nat.card_congr (funcStabilizerLastClusterEquiv K n (Z₀ := Z₀)), Nat.card_prod,
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype,
    Fintype.card_subtype, card_perm_fix_last n, card_perm_fix_last K, mul_assoc]

/-- `Fintype.card` version of `natCard_funcStabilizer_lastClusterLastProj`. -/
theorem card_funcStabilizer_lastClusterLastProj (K n : ℕ) {Z₀ : Type*} [Nontrivial Z₀]
    [Fintype (funcStabilizer (NestedSymGroup (K + 1) (n + 1))
      (lastClusterLastProj K n (Z₀ := Z₀)))] :
    Fintype.card (funcStabilizer (NestedSymGroup (K + 1) (n + 1))
        (lastClusterLastProj K n (Z₀ := Z₀))) =
      ((n + 1).factorial) ^ K * n.factorial * K.factorial :=
  Nat.card_eq_fintype_card.symm.trans (natCard_funcStabilizer_lastClusterLastProj K n)

/-- Orbit-stabilizer cardinality check (Example A.1): `|O_F| = (K + 1) * (n + 1)`. -/
theorem ncard_funcOrbit_lastClusterLastProj (K n : ℕ) {Z₀ : Type*} [Nontrivial Z₀] :
    (funcOrbit (NestedSymGroup (K + 1) (n + 1))
        (lastClusterLastProj K n (Z₀ := Z₀))).ncard = (K + 1) * (n + 1) := by
  rw [ncard_funcOrbit_eq_div, card_nestedSymGroup, natCard_funcStabilizer_lastClusterLastProj K n,
    show (n + 1).factorial ^ (K + 1) * (K + 1).factorial =
        ((K + 1) * (n + 1)) * (((n + 1).factorial) ^ K * n.factorial * K.factorial) from by
      rw [pow_succ, Nat.factorial_succ (n := n), Nat.factorial_succ (n := K)]; ring,
    Nat.mul_div_cancel _ (by positivity)]

end OrbitStabilizer

/-! ### Section 2: Section 4.2.1 & 4.2.2 — Two-Layer Hierarchical Setup and Eq. (4.3) -/

/-- Variable-length cluster data $\mathcal{Z}_0^* = \bigcup_{m \ge 0} \mathcal{Z}_0^m$. -/
abbrev ClusterData (Z₀ : Type*) : Type _ := Σ m : ℕ, Fin m → Z₀

/-- Two-layer hierarchical data vector with $K$ variable-length clusters. -/
abbrev HierarchicalData (K : ℕ) (Z₀ : Type*) : Type _ := Fin K → ClusterData Z₀

private theorem measurable_of_sigma {α W : Type*} {β : α → Type*}
    [∀ a, MeasurableSpace (β a)] [MeasurableSpace W] {f : Sigma β → W}
    (hf : ∀ a, Measurable (fun v : β a ↦ f ⟨a, v⟩)) : Measurable f := fun _ hs ↦
  MeasurableSpace.measurableSet_iInf.mpr fun a ↦ MeasurableSpace.map_def.mpr ((hf a) hs)

private theorem measurable_sigma_mk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    (a : α) : Measurable (Sigma.mk a : β a → Sigma β) := fun _ hs ↦
  MeasurableSpace.map_def.mp (MeasurableSpace.measurableSet_iInf.mp hs a)

private theorem measurableSet_singleton_hier {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    [MeasurableSingletonClass Z₀] (z : HierarchicalData K Z₀) : MeasurableSet {z} := by
  rw [show {z} = ⋂ i : Fin K, (fun w : HierarchicalData K Z₀ ↦ w i) ⁻¹' {z i} by
    ext w; simp [funext_iff]]
  refine MeasurableSet.iInter fun i ↦ (measurable_pi_apply i)
    (MeasurableSpace.measurableSet_iInf.mpr fun m ↦ MeasurableSpace.map_def.mpr ?_)
  by_cases hm : m = (z i).1
  · subst hm; exact (show Sigma.mk (z i).1 ⁻¹' ({z i} : Set (ClusterData Z₀)) = {(z i).2} by
      ext v; simp [Sigma.ext_iff]) ▸ measurableSet_singleton _
  · exact (show Sigma.mk m ⁻¹' ({z i} : Set (ClusterData Z₀)) = ∅ by
      ext v; simp [Sigma.ext_iff, hm]) ▸ MeasurableSet.empty

private theorem sum_fin_eq_one {n : ℕ} (hn : n = 1) (φ : Fin n → ℝ) :
    ∑ j : Fin n, φ j = φ ⟨0, hn ▸ Nat.zero_lt_one⟩ := by subst hn; exact Fin.sum_univ_one φ

private theorem sum_fin_eq_two {n : ℕ} (hn : n = 2) (φ : Fin n → ℝ) :
    ∑ j : Fin n, φ j = φ ⟨0, hn ▸ Nat.zero_lt_two⟩ + φ ⟨1, hn ▸ Nat.one_lt_two⟩ := by
  subst hn; exact Fin.sum_univ_two φ

/-- The vector of cluster sizes `N_i = (z i).1` of `z : HierarchicalData K Z₀`. -/
def clusterSizes {K : ℕ} {Z₀ : Type*} (z : HierarchicalData K Z₀) : Fin K → ℕ := fun i ↦ (z i).1

theorem clusterSizes_def {K : ℕ} {Z₀ : Type*} (z : HierarchicalData K Z₀) :
    clusterSizes z = fun i ↦ (z i).1 := by unfold clusterSizes; rfl

@[simp, grind =] theorem clusterSizes_apply {K : ℕ} {Z₀ : Type*} (z : HierarchicalData K Z₀)
    (i : Fin K) : clusterSizes z i = (z i).1 := by unfold clusterSizes; rfl

theorem measurable_clusterSizes {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀] :
    Measurable (clusterSizes (K := K) (Z₀ := Z₀)) :=
  Measurable.of_eval fun i ↦ (measurable_of_sigma fun _ ↦ measurable_const).comp
    (measurable_pi_apply i)

/-- Within-cluster permutation action on variable-length hierarchical data. -/
def withinClusterAction {K : ℕ} {Z₀ : Type*} (σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m))
    (z : HierarchicalData K Z₀) : HierarchicalData K Z₀ :=
  fun i ↦ ⟨(z i).1, permAction (σ (z i).1 i) (z i).2⟩

theorem withinClusterAction_def {K : ℕ} {Z₀ : Type*}
    (σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m)) (z : HierarchicalData K Z₀) :
    withinClusterAction σ z = fun i ↦ ⟨(z i).1, permAction (σ (z i).1 i) (z i).2⟩ := by
  unfold withinClusterAction; rfl

@[simp, grind =] theorem withinClusterAction_apply {K : ℕ} {Z₀ : Type*}
    (σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m)) (z : HierarchicalData K Z₀) (i : Fin K) :
    withinClusterAction σ z i = ⟨(z i).1, permAction (σ (z i).1 i) (z i).2⟩ := by
  unfold withinClusterAction; rfl

@[simp, grind =] theorem clusterSizes_withinClusterAction {K : ℕ} {Z₀ : Type*}
    (σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m)) (z : HierarchicalData K Z₀) :
    clusterSizes (withinClusterAction σ z) = clusterSizes z := by ext i; simp

@[simp, grind =] theorem withinClusterAction_one {K : ℕ} {Z₀ : Type*}
    (z : HierarchicalData K Z₀) : withinClusterAction (fun _ _ ↦ 1) z = z := by
  funext i; rw [withinClusterAction_apply]; exact Sigma.ext rfl (heq_of_eq (by simp))

theorem withinClusterAction_mul {K : ℕ} {Z₀ : Type*}
    (σ₁ σ₂ : (m : ℕ) → Fin K → Equiv.Perm (Fin m)) (z : HierarchicalData K Z₀) :
    withinClusterAction (fun m i ↦ σ₁ m i * σ₂ m i) z =
      withinClusterAction σ₁ (withinClusterAction σ₂ z) := by
  funext i; rw [withinClusterAction_apply, withinClusterAction_apply, withinClusterAction_apply]
  exact Sigma.ext rfl (heq_of_eq (by simp [permAction_mul]))

theorem measurable_withinClusterAction {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m)) :
    Measurable (withinClusterAction (K := K) (Z₀ := Z₀) σ) := by
  refine Measurable.of_eval fun i ↦ ?_
  rw [show (fun z : HierarchicalData K Z₀ ↦ withinClusterAction σ z i) =
      (fun c : ClusterData Z₀ ↦ (⟨c.1, permAction (σ c.1 i) c.2⟩ : ClusterData Z₀)) ∘
        (fun z ↦ z i) from funext fun z ↦ withinClusterAction_apply σ z i]
  exact (measurable_of_sigma fun m ↦ (measurable_sigma_mk m).comp
    (measurable_permAction (σ m i))).comp (measurable_pi_apply i)

/-- Assumption 4.2: `P` is invariant under all within-cluster permutations. -/
def IsWithinClusterExchangeable {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (P : Measure (HierarchicalData K Z₀)) : Prop :=
  ∀ σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m), Measure.map (withinClusterAction σ) P = P

theorem isWithinClusterExchangeable_def {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (P : Measure (HierarchicalData K Z₀)) :
    IsWithinClusterExchangeable P ↔
      ∀ σ : (m : ℕ) → Fin K → Equiv.Perm (Fin m),
        Measure.map (withinClusterAction σ) P = P := Iff.rfl

/-- Assumption 4.3: `P` is invariant under cluster permutations. -/
def IsBetweenClusterExchangeable {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (P : Measure (HierarchicalData K Z₀)) : Prop :=
  IsDistInvariant (permAction (n := K) (Z₀ := ClusterData Z₀)) P

theorem isBetweenClusterExchangeable_def {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (P : Measure (HierarchicalData K Z₀)) :
    IsBetweenClusterExchangeable P ↔
      IsDistInvariant (permAction (n := K) (Z₀ := ClusterData Z₀)) P := Iff.rfl

/-- Assumption 4.1: `N` is independent of `Z_full`, with mutually independent sizes `N_i`. -/
def HasIndependentClusterSizes {Ω Z₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Z₀]
    (K : ℕ) (P : Measure Ω) (N : Ω → Fin K → ℕ) (Z_full : Ω → Fin K → ℕ → Z₀) : Prop :=
  ProbabilityTheory.IndepFun N Z_full P ∧ ProbabilityTheory.iIndepFun (fun i ω ↦ N ω i) P

theorem hasIndependentClusterSizes_def {Ω Z₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Z₀]
    (K : ℕ) (P : Measure Ω) (N : Ω → Fin K → ℕ) (Z_full : Ω → Fin K → ℕ → Z₀) :
    HasIndependentClusterSizes K P N Z_full ↔
      ProbabilityTheory.IndepFun N Z_full P ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ N ω i) P := Iff.rfl

/-- Truncating an infinite cluster array `Z_full` at sizes `N` yields `HierarchicalData K Z₀`. -/
def truncateClusters {K : ℕ} {Z₀ : Type*} (N : Fin K → ℕ) (Z_full : Fin K → ℕ → Z₀) :
    HierarchicalData K Z₀ := fun i ↦ ⟨N i, fun j ↦ Z_full i j.1⟩

theorem truncateClusters_def {K : ℕ} {Z₀ : Type*} (N : Fin K → ℕ) (Z_full : Fin K → ℕ → Z₀) :
    truncateClusters N Z_full = fun i ↦ ⟨N i, fun j ↦ Z_full i j.1⟩ := by
  unfold truncateClusters; rfl

@[simp, grind =] theorem truncateClusters_apply {K : ℕ} {Z₀ : Type*} (N : Fin K → ℕ)
    (Z_full : Fin K → ℕ → Z₀) (i : Fin K) :
    truncateClusters N Z_full i = ⟨N i, fun j ↦ Z_full i j.1⟩ := by
  unfold truncateClusters; rfl

theorem measurable_truncateClusters_pair {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀] :
    Measurable (fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦ truncateClusters p.1 p.2) := by
  refine Measurable.of_eval fun i s hs ↦ ?_
  have hset : (fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦ truncateClusters p.1 p.2 i) ⁻¹' s =
      ⋃ n : ℕ, {p | p.1 i = n} ∩ {p | (fun j : Fin n ↦ p.2 i j.1) ∈ Sigma.mk n ⁻¹' s} := by
    ext ⟨N, Z⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, truncateClusters_apply]
    exact ⟨fun hm ↦ ⟨N i, rfl, by simpa using hm⟩, fun ⟨n, hn, hm⟩ ↦ by subst hn; simpa using hm⟩
  rw [hset]; exact MeasurableSet.iUnion fun n ↦
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const).inter <|
      (Measurable.of_eval fun j ↦ (measurable_pi_apply j.1).comp
        ((measurable_pi_apply i).comp measurable_snd))
        (MeasurableSpace.map_def.mp (MeasurableSpace.measurableSet_iInf.mp hs n))

private def finPermLift {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  if hk : k < m then (τ ⟨k, hk⟩).1 else k

private noncomputable def finPermLiftEquiv {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm ℕ :=
  Equiv.ofBijective (finPermLift τ) (show Function.Bijective (finPermLift τ) from
    ⟨fun a b hab ↦ by
      dsimp [finPermLift] at hab; split_ifs at hab with ha hb hb
      · exact congr_arg Fin.val (τ.injective (Fin.ext hab))
      · exact absurd (hab ▸ (τ ⟨a, ha⟩).isLt) hb
      · exact absurd (hab.symm ▸ (τ ⟨b, hb⟩).isLt) ha
      · exact hab,
    fun b ↦ if hb : b < m then ⟨(τ⁻¹ ⟨b, hb⟩).1, by simp [finPermLift]⟩
      else ⟨b, by simp [finPermLift, hb]⟩⟩)

private theorem measurable_permActionNat {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (ρ : Fin K → Equiv.Perm ℕ) :
    Measurable (fun z : Fin K → ℕ → Z₀ ↦ fun i k ↦ z i ((ρ i)⁻¹ k)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
    (measurable_pi_apply ((ρ i)⁻¹ k)).comp (measurable_pi_apply i)

/-- Under Assumption 4.1 (`HasIndependentClusterSizes`), if `N` is permutation-invariant in law
and `Z_full` is between-cluster and finite-within-cluster exchangeable, then the truncated
hierarchical law is within- and between-cluster exchangeable. -/
theorem hasIndependentClusterSizes_distInvariant {Ω Z₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z₀] (K : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Fin K → ℕ) (Z_full : Ω → Fin K → ℕ → Z₀)
    (hN_meas : Measurable N) (hZ_meas : Measurable Z_full)
    (hindep : HasIndependentClusterSizes K P N Z_full)
    (hN_exch : IsDistInvariant (permAction (n := K) (Z₀ := ℕ)) (P.map N))
    (hZ_between : IsDistInvariant (permAction (n := K) (Z₀ := ℕ → Z₀)) (P.map Z_full))
    (hZ_within : ∀ ρ : Fin K → Equiv.Perm ℕ,
      Measure.map (fun z i k ↦ z i ((ρ i)⁻¹ k)) (P.map Z_full) = P.map Z_full) :
    let Q := P.map (fun ω ↦ truncateClusters (N ω) (Z_full ω))
    IsWithinClusterExchangeable Q ∧ IsBetweenClusterExchangeable Q := by
  intro Q
  have hQ_eq : Q = ((P.map N).prod (P.map Z_full)).map
      (fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦ truncateClusters p.1 p.2) := by
    dsimp [Q]; rw [← (indepFun_iff_map_prod_eq_prod_map_map hN_meas.aemeasurable
      hZ_meas.aemeasurable).mp hindep.1, Measure.map_map measurable_truncateClusters_pair
      (hN_meas.prodMk hZ_meas)]; rfl
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z_full) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  refine ⟨fun σ ↦ ?_, (isBetweenClusterExchangeable_def _).mpr ((isDistInvariant_def _ _).mpr
      fun π ↦ ?_)⟩
  · rw [hQ_eq, Measure.map_map (measurable_withinClusterAction σ) measurable_truncateClusters_pair]
    have hcomp_eq : (withinClusterAction σ ∘
        fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦ truncateClusters p.1 p.2) = fun p ↦
        truncateClusters p.1 (fun i k ↦ p.2 i ((finPermLiftEquiv (σ (p.1 i) i))⁻¹ k)) := by
      funext ⟨n, z⟩ i; dsimp only; rw [Function.comp_apply, withinClusterAction_apply,
        truncateClusters_apply, truncateClusters_apply]
      congr 1; funext j; dsimp only; rw [permAction_apply]
      exact congr_arg (z i) ((Equiv.symm_apply_eq _).mpr
        (by simp [finPermLiftEquiv, finPermLift])).symm
    have hm_lhs : Measurable (fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦ truncateClusters p.1
        (fun i k ↦ p.2 i ((finPermLiftEquiv (σ (p.1 i) i))⁻¹ k))) :=
      hcomp_eq ▸ (measurable_withinClusterAction σ).comp measurable_truncateClusters_pair
    rw [hcomp_eq]; ext s hs
    rw [Measure.map_apply hm_lhs hs, Measure.map_apply measurable_truncateClusters_pair hs,
      Measure.prod_apply (hm_lhs hs), Measure.prod_apply (measurable_truncateClusters_pair hs)]
    refine lintegral_congr fun n ↦ ?_
    let ρ : Fin K → Equiv.Perm ℕ := fun i ↦ finPermLiftEquiv (σ (n i) i)
    have hm1 : Measurable (fun z : Fin K → ℕ → Z₀ ↦ truncateClusters n z) :=
      measurable_truncateClusters_pair.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun z : Fin K → ℕ → Z₀ ↦
        truncateClusters n (fun i k ↦ z i ((ρ i)⁻¹ k))) := hm1.comp (measurable_permActionNat ρ)
    change (P.map Z_full) ((fun z ↦ truncateClusters n (fun i k ↦ z i ((ρ i)⁻¹ k))) ⁻¹' s) =
      (P.map Z_full) ((fun z ↦ truncateClusters n z) ⁻¹' s)
    rw [← Measure.map_apply hm2 hs, ← Measure.map_apply hm1 hs,
      show Measure.map (fun z ↦ truncateClusters n (fun i k ↦ z i ((ρ i)⁻¹ k))) (P.map Z_full) =
        Measure.map (fun z ↦ truncateClusters n z)
          (Measure.map (fun z i k ↦ z i ((ρ i)⁻¹ k)) (P.map Z_full)) from
        (Measure.map_map hm1 (measurable_permActionNat ρ)).symm, hZ_within ρ]
  · rw [hQ_eq, Measure.map_map (measurable_permAction π) measurable_truncateClusters_pair]
    have hcomm : (permAction π ∘ fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦
        truncateClusters p.1 p.2) = (fun p : (Fin K → ℕ) × (Fin K → ℕ → Z₀) ↦
          truncateClusters p.1 p.2) ∘ (Prod.map (permAction π) (permAction π)) := by
      funext ⟨n, z⟩ i
      simp only [Function.comp_apply, Prod.map_apply, permAction_apply, truncateClusters_apply]
      have hs : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : ℕ → Z₀),
          (⟨m₁, fun j : Fin m₁ ↦ f j.1⟩ : ClusterData Z₀) = ⟨m₂, fun j : Fin m₂ ↦ f j.1⟩ :=
        fun hm _ ↦ by subst hm; rfl
      exact hs (permAction_apply π n i).symm _
    rw [hcomm, ← Measure.map_map measurable_truncateClusters_pair
      ((measurable_permAction π).prodMap (measurable_permAction π)),
      ← Measure.map_prod_map (P.map N) (P.map Z_full) (measurable_permAction π)
        (measurable_permAction π),
      (isDistInvariant_def _ _).mp hN_exch π, (isDistInvariant_def _ _).mp hZ_between π]

/-! #### Exact Fiber-Counting Reduction (Equation (4.3)) -/

private def piSplitAtEquiv {K : ℕ} (α : Fin (K + 1) → Type*) (i : Fin (K + 1)) :
    ((k : Fin (K + 1)) → α k) ≃ α i × ((k : {k : Fin (K + 1) // k ≠ i}) → α k.1) where
  toFun σ := (σ i, fun k ↦ σ k.1)
  invFun p k := if h : k = i then h ▸ p.1 else p.2 ⟨k, h⟩
  left_inv σ := funext fun k ↦ if h : k = i then by subst h; simp else by simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨k, hk⟩ ↦ by simp [hk])

private theorem sum_pi_eval_const {K : ℕ} (n : Fin (K + 1) → ℕ) (i : Fin (K + 1))
    (g : Equiv.Perm (Fin (n i)) → ℝ) :
    (∑ σ : (k : Fin (K + 1)) → Equiv.Perm (Fin (n k)), g (σ i)) =
      ((∏ k ∈ Finset.univ.erase i, (n k).factorial : ℕ) : ℝ) *
        ∑ τ : Equiv.Perm (Fin (n i)), g τ := by
  classical
  rw [Fintype.sum_equiv (piSplitAtEquiv (fun k ↦ Equiv.Perm (Fin (n k))) i)
    (fun σ ↦ g (σ i)) (fun p ↦ g p.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Fintype.card_pi, ← Finset.prod_coe_sort (Finset.univ.erase i)]; simp_rw [Fintype.card_perm,
    Fintype.card_fin]
  exact congr_arg (· * _) (congr_arg Nat.cast (Fintype.prod_equiv (⟨fun k ↦ ⟨k.1,
    Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩, fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : {k : Fin (K + 1) // k ≠ i} ≃ ↥(Finset.univ.erase i))
    _ _ fun _ ↦ rfl))

/-- Exact combinatorial fiber-counting identity underlying equation (4.3)
(`\label{eq:hierarchical_hat_t}`, `examples.tex:161-169`). -/
theorem hierarchical_fiber_sum_eq (K : ℕ) (n : Fin (K + 1) → ℕ) (hn : ∀ i, 0 < n i)
    (F : (i : Fin (K + 1)) → Fin (n i) → ℝ) :
    (1 / (((K + 1).factorial : ℝ) * ∏ k : Fin (K + 1), ((n k).factorial : ℝ))) *
        ∑ π : Equiv.Perm (Fin (K + 1)),
          ∑ σ : (k : Fin (K + 1)) → Equiv.Perm (Fin (n k)),
            F (π⁻¹ (Fin.last K))
              ((σ (π⁻¹ (Fin.last K)))⁻¹ ⟨n (π⁻¹ (Fin.last K)) - 1, Nat.sub_lt (hn _) one_pos⟩) =
      (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / (n i : ℝ)) * ∑ j : Fin (n i), F i j := by
  classical
  have hinner : ∀ i : Fin (K + 1),
      (∑ σ : (k : Fin (K + 1)) → Equiv.Perm (Fin (n k)),
        F i ((σ i)⁻¹ ⟨n i - 1, Nat.sub_lt (hn i) one_pos⟩)) =
      ((∏ k ∈ Finset.univ.erase i, (n k).factorial : ℕ) : ℝ) *
        (((n i - 1).factorial : ℝ) * ∑ j : Fin (n i), F i j) := fun i ↦ by
    rw [sum_pi_eval_const n i (fun τ ↦ F i (τ⁻¹ ⟨n i - 1, Nat.sub_lt (hn i) one_pos⟩))]
    congr 1; rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun τ : Equiv.Perm (Fin (n i)) ↦ τ⁻¹ ⟨n i - 1, Nat.sub_lt (hn i) one_pos⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2], Finset.sum_const,
      nsmul_eq_mul, card_perm_inv_apply_eq' ⟨n i - 1, Nat.sub_lt (hn i) one_pos⟩ j]
  simp_rw [hinner]
  let Φ : Fin (K + 1) → ℝ := fun i ↦ ((∏ k ∈ Finset.univ.erase i, (n k).factorial : ℕ) : ℝ) *
    (((n i - 1).factorial : ℝ) * ∑ j : Fin (n i), F i j)
  have houter : (∑ π : Equiv.Perm (Fin (K + 1)), Φ (π⁻¹ (Fin.last K))) =
      (K.factorial : ℝ) * ∑ i : Fin (K + 1), Φ i := by
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun π : Equiv.Perm (Fin (K + 1)) ↦ π⁻¹ (Fin.last K)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2], Finset.sum_const,
      nsmul_eq_mul, card_perm_inv_apply_eq K (Fin.last K) i]
  rw [houter, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp0 : ((∏ k ∈ Finset.univ.erase i, (n k).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _)
  have hni0 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  dsimp only [Φ]
  rw [show ((K + 1).factorial : ℝ) = (K + 1 : ℝ) * (K.factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; ring,
    show (∏ k : Fin (K + 1), ((n k).factorial : ℝ)) = ((n i).factorial : ℝ) *
        ((∏ k ∈ Finset.univ.erase i, (n k).factorial : ℕ) : ℝ) by
      rw [← Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun k ↦ (n k).factorial)
        (Finset.mem_univ i), Nat.cast_mul],
    show ((n i).factorial : ℝ) = (n i : ℝ) * ((n i - 1).factorial : ℝ) by
      rw [← Nat.mul_factorial_pred (hn i).ne']; push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K), hp0,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), hni0]

/-! #### Section 4.2.2: Equal-Size Hierarchical Supervised Learning (via Corollary 3.1) -/

/-- Observation map for equal-size hierarchical supervised learning (`examples.tex:147`). -/
def hierarchicalObs (K n : ℕ) {X : Type*} (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) :
    (Fin K → Fin (n + 1) → X × ℝ) × (Fin n → X × ℝ) × X :=
  (fun i ↦ z i.castSucc, fun j ↦ z (Fin.last K) j.castSucc, (z (Fin.last K) (Fin.last n)).1)

theorem hierarchicalObs_def (K n : ℕ) {X : Type*} (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) :
    hierarchicalObs K n z = (fun i ↦ z i.castSucc, fun j ↦ z (Fin.last K) j.castSucc,
      (z (Fin.last K) (Fin.last n)).1) := by rw [hierarchicalObs]

/-- Projection map `η` extracting the target covariate $x_{n+1}^{(K+1)}$. -/
def hierarchicalProjEta (K n : ℕ) {X : Type*}
    (o : (Fin K → Fin (n + 1) → X × ℝ) × (Fin n → X × ℝ) × X) : X := o.2.2

@[grind =] theorem projMap_hierarchicalObs_eta (K n : ℕ) {X : Type*}
    (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) :
    projMap (hierarchicalObs K n) (hierarchicalProjEta K n) z =
      (z (Fin.last K) (Fin.last n)).1 := by
  rw [projMap_apply, hierarchicalObs_def, hierarchicalProjEta]

/-- Non-conformity score transformation `V(z)_{ij} = |y_{ij} - μhat(x_{ij})|`. -/
def hierarchicalResidualTransform {K n : ℕ} {X : Type*} (μhat : X → ℝ)
    (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) : Fin (K + 1) → Fin (n + 1) → ℝ :=
  fun i j ↦ |(z i j).2 - μhat (z i j).1|

@[simp, grind =] theorem hierarchicalResidualTransform_apply {K n : ℕ} {X : Type*}
    (μhat : X → ℝ) (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) (i : Fin (K + 1)) (j : Fin (n + 1)) :
    hierarchicalResidualTransform μhat z i j = |(z i j).2 - μhat (z i j).1| := by
  rw [hierarchicalResidualTransform]

theorem isDetEquivariant_hierarchicalResidualTransform {K n : ℕ} {X : Type*} (μhat : X → ℝ) :
    IsDetEquivariant (nestedPermAction (K := K + 1) (n := n + 1) (Z₀ := X × ℝ))
      (nestedPermAction (K := K + 1) (n := n + 1) (Z₀ := ℝ))
      (hierarchicalResidualTransform μhat) :=
  (isDetEquivariant_def _ _ _).mpr fun _ _ ↦ by ext _ _; simp

theorem measurable_hierarchicalResidualTransform {K n : ℕ} {X : Type*} [MeasurableSpace X]
    {μhat : X → ℝ} (hμ : Measurable μhat) :
    Measurable (hierarchicalResidualTransform (K := K) (n := n) μhat) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ continuous_abs.measurable.comp
    ((measurable_snd.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))).sub
      (hμ.comp (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))))

/-- Weighted empirical pinball objective for equal-size hierarchical data (equation (4.3)). -/
noncomputable def hierarchicalWeightedObj {K n : ℕ} {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) (t : X → ℝ) : ℝ :=
  (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / (n + 1 : ℝ)) *
    ∑ j : Fin (n + 1), pinballLoss α (t (z i j).1) |(z i j).2 - μhat (z i j).1| + R t

theorem hierarchicalWeightedObj_def {K n : ℕ} {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) (t : X → ℝ) :
    hierarchicalWeightedObj μhat α R z t = (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1),
      (1 / (n + 1 : ℝ)) * ∑ j : Fin (n + 1),
        pinballLoss α (t (z i j).1) |(z i j).2 - μhat (z i j).1| + R t := by
  rw [hierarchicalWeightedObj]

/-- Exact reduction of the `NestedSymGroup (K + 1) (n + 1)` Projected C-SymmPI orbit objective to
`hierarchicalWeightedObj`. -/
theorem hierarchical_orbit_obj_eq_weightedObj {K n : ℕ} {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (K + 1) → Fin (n + 1) → X × ℝ) (t : X → ℝ) :
    projCSymmpiObj (nestedPermAction (K := K + 1) (n := n + 1) (Z₀ := X × ℝ))
        (nestedPermAction (K := K + 1) (n := n + 1) (Z₀ := ℝ))
        (hierarchicalObs K n) (hierarchicalProjEta K n)
        (hierarchicalResidualTransform μhat) (lastClusterLastProj K n) α R z t =
      hierarchicalWeightedObj μhat α R z t := by
  rw [projCSymmpiObj_def, cSymmpiObj_def, hierarchicalWeightedObj_def]; congr 1
  rw [card_nestedSymGroup, show (((n + 1).factorial ^ (K + 1) * (K + 1).factorial : ℕ) : ℝ) =
      ((K + 1).factorial : ℝ) * ∏ _k : Fin (K + 1), ((n + 1).factorial : ℝ) by
    push_cast; simp [Finset.prod_const, Finset.card_univ, mul_comm]]
  have hsum_eq :
      (∑ g : NestedSymGroup (K + 1) (n + 1),
        pinballLoss α (t (projMap (hierarchicalObs K n) (hierarchicalProjEta K n)
          (nestedPermAction g z)))
          (lastClusterLastProj K n (nestedPermAction g (hierarchicalResidualTransform μhat z)))) =
      ∑ π : Equiv.Perm (Fin (K + 1)), ∑ σ : Fin (K + 1) → Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t (z (π⁻¹ (Fin.last K)) ((σ (π⁻¹ (Fin.last K)))⁻¹ (Fin.last n))).1)
          |(z (π⁻¹ (Fin.last K)) ((σ (π⁻¹ (Fin.last K)))⁻¹ (Fin.last n))).2 -
            μhat (z (π⁻¹ (Fin.last K)) ((σ (π⁻¹ (Fin.last K)))⁻¹ (Fin.last n))).1| := by
    simp only [projMap_hierarchicalObs_eta, lastClusterLastProj_apply, nestedPermAction_apply,
      hierarchicalResidualTransform_apply]
    rw [Fintype.sum_equiv SemidirectProduct.equivProd _ (fun p ↦
      pinballLoss α (t (z (p.2⁻¹ (Fin.last K)) ((p.1 (Fin.last K))⁻¹ (Fin.last n))).1)
        |(z (p.2⁻¹ (Fin.last K)) ((p.1 (Fin.last K))⁻¹ (Fin.last n))).2 -
          μhat (z (p.2⁻¹ (Fin.last K)) ((p.1 (Fin.last K))⁻¹ (Fin.last n))).1|)
      (fun _ ↦ by simp [SemidirectProduct.equivProd]), Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ ↦ (Fintype.sum_equiv (⟨fun σ k ↦ σ (π⁻¹ k),
      fun σ k ↦ σ (π k), fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩ :
        (Fin (K + 1) → Equiv.Perm (Fin (n + 1))) ≃ _) _ _ fun _ ↦ rfl).symm
  rw [hsum_eq, show (Fin.last n : Fin (n + 1)) = ⟨n, Nat.sub_lt (Nat.succ_pos n) one_pos⟩ from rfl]
  simpa using hierarchical_fiber_sum_eq K (fun _ ↦ n + 1) (fun _ ↦ Nat.succ_pos n)
    (fun i j ↦ pinballLoss α (t (z i j).1) |(z i j).2 - μhat (z i j).1|)

/-- Near-conditional coverage for equal-size two-layer hierarchical supervised learning (Section
4.2.2), deduced directly from `projCSymmpi_near_conditional_coverage` (Corollary 3.1). -/
theorem hierarchical_supervised_near_conditional_coverage {K n : ℕ} {X : Type*}
    [MeasurableSpace X] (P : Measure (Fin (K + 1) → Fin (n + 1) → X × ℝ))
    (μhat : X → ℝ) (α : ℝ) {R : (X → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hdist : IsDistInvariant (nestedPermAction (K := K + 1) (n := n + 1) (Z₀ := X × ℝ)) P)
    {t_hat : (Fin (K + 1) → Fin (n + 1) → X × ℝ) → X → ℝ}
    (ht_inv : ∀ g : NestedSymGroup (K + 1) (n + 1), ∀ z, t_hat (nestedPermAction g z) = t_hat z)
    (ht_min : ∀ z, ∀ t : X → ℝ,
      hierarchicalWeightedObj μhat α R z (t_hat z) ≤ hierarchicalWeightedObj μhat α R z t)
    (hρ : ∀ g : NestedSymGroup (K + 1) (n + 1),
      AEMeasurable (nestedPermAction g (Z₀ := X × ℝ)) P) (f : X → ℝ)
    (hres_int : Integrable (fun z ↦ f (z (Fin.last K) (Fin.last n)).1 *
      (covIndicator (hierarchicalObs K n)
        (projCSymmpiSet (hierarchicalObs K n) (hierarchicalProjEta K n)
          (hierarchicalResidualTransform μhat) (lastClusterLastProj K n) t_hat) z - (1 - α))) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (fun z ↦
      if |(z (Fin.last K) (Fin.last n)).2 - μhat (z (Fin.last K) (Fin.last n)).1| =
          t_hat z (z (Fin.last K) (Fin.last n)).1 then
        |f (z (Fin.last K) (Fin.last n)).1| else 0) P) :
    |∫ z, f (z (Fin.last K) (Fin.last n)).1 *
        (covIndicator (hierarchicalObs K n)
          (projCSymmpiSet (hierarchicalObs K n) (hierarchicalProjEta K n)
            (hierarchicalResidualTransform μhat) (lastClusterLastProj K n) t_hat) z -
          (1 - α)) ∂P| ≤
      penaltyError P R t_hat f +
        interpError P (projMap (hierarchicalObs K n) (hierarchicalProjEta K n))
          (hierarchicalResidualTransform μhat) (lastClusterLastProj K n) t_hat f :=
  projCSymmpi_near_conditional_coverage P
    (nestedPermAction (K := K + 1) (n := n + 1)) (nestedPermAction (K := K + 1) (n := n + 1))
    (hierarchicalObs K n) (hierarchicalProjEta K n) (hierarchicalResidualTransform μhat)
    (lastClusterLastProj K n) α hR hdist (isDetEquivariant_hierarchicalResidualTransform μhat)
    ((isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr ⟨ht_inv, fun z f' ε ↦ by
      rw [← projCSymmpiObj_def, hierarchical_orbit_obj_eq_weightedObj,
        ← projCSymmpiObj_def, hierarchical_orbit_obj_eq_weightedObj]; exact ht_min z _⟩)
    hρ f (by simpa only [projMap_hierarchicalObs_eta] using hres_int) hdir_int
    (by simpa only [lastClusterLastProj_apply, hierarchicalResidualTransform_apply,
      projMap_hierarchicalObs_eta] using hitp_int)
  |>.trans_eq rfl |> fun h ↦ by simpa only [projMap_hierarchicalObs_eta] using h

/-! #### Section 4.2.2: Heterogeneous-Size Hierarchical Supervised Learning -/

/-- Weighted empirical pinball objective on variable-length `HierarchicalData (K + 1) (X × ℝ)`
(equation (4.3) with heterogeneous cluster sizes `(z i).1`). -/
noncomputable def hierarchicalDataWeightedObj {K : ℕ} {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : HierarchicalData (K + 1) (X × ℝ)) (t : X → ℝ) : ℝ :=
  (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
    ∑ j : Fin (z i).1, pinballLoss α (t ((z i).2 j).1) |((z i).2 j).2 - μhat ((z i).2 j).1| + R t

theorem hierarchicalDataWeightedObj_def {K : ℕ} {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : HierarchicalData (K + 1) (X × ℝ)) (t : X → ℝ) :
    hierarchicalDataWeightedObj μhat α R z t = (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1),
      (1 / ((z i).1 : ℝ)) * ∑ j : Fin (z i).1,
        pinballLoss α (t ((z i).2 j).1) |((z i).2 j).2 - μhat ((z i).2 j).1| + R t := by
  rw [hierarchicalDataWeightedObj]

/-- Exact reduction of the `(S_out × S_in)` orbit average to `hierarchicalDataWeightedObj` for any
variable-length hierarchical data vector `z` with strictly positive cluster sizes. -/
theorem hierarchical_heterogeneous_orbit_sum_eq_weightedObj {K : ℕ} {X : Type*}
    (μhat : X → ℝ) (α : ℝ) (R : (X → ℝ) → ℝ) (z : HierarchicalData (K + 1) (X × ℝ))
    (hz : ∀ i : Fin (K + 1), 0 < (z i).1) (t : X → ℝ) :
    (1 / (((K + 1).factorial : ℝ) * ∏ k : Fin (K + 1), (((z k).1).factorial : ℝ))) *
        ∑ π : Equiv.Perm (Fin (K + 1)),
          ∑ σ : (k : Fin (K + 1)) → Equiv.Perm (Fin (z k).1),
            pinballLoss α (t (((z (π⁻¹ (Fin.last K))).2 ((σ (π⁻¹ (Fin.last K)))⁻¹
              ⟨(z (π⁻¹ (Fin.last K))).1 - 1, Nat.sub_lt (hz _) one_pos⟩)).1))
              |((z (π⁻¹ (Fin.last K))).2 ((σ (π⁻¹ (Fin.last K)))⁻¹
                ⟨(z (π⁻¹ (Fin.last K))).1 - 1, Nat.sub_lt (hz _) one_pos⟩)).2 -
                μhat (((z (π⁻¹ (Fin.last K))).2 ((σ (π⁻¹ (Fin.last K)))⁻¹
                  ⟨(z (π⁻¹ (Fin.last K))).1 - 1, Nat.sub_lt (hz _) one_pos⟩)).1)| + R t =
      hierarchicalDataWeightedObj μhat α R z t := by
  rw [hierarchicalDataWeightedObj_def]; congr 1
  exact hierarchical_fiber_sum_eq K (clusterSizes z) hz
    (fun i j ↦ pinballLoss α (t ((z i).2 j).1) |((z i).2 j).2 - μhat ((z i).2 j).1|)

/-- Last element of a non-empty `ClusterData Z₀`, guarded by `0 < c.1`. -/
def clusterLastElem {Z₀ : Type*} (c : ClusterData Z₀) (hc : 0 < c.1) : Z₀ :=
  c.2 ⟨c.1 - 1, Nat.sub_lt hc one_pos⟩

theorem clusterLastElem_def {Z₀ : Type*} (c : ClusterData Z₀) (hc : 0 < c.1) :
    clusterLastElem c hc = c.2 ⟨c.1 - 1, Nat.sub_lt hc one_pos⟩ := by
  unfold clusterLastElem; rfl

/-- Target element of the last cluster in `HierarchicalData (K + 1) Z₀`. -/
def hierLast {K : ℕ} {Z₀ : Type*} (z : HierarchicalData (K + 1) Z₀)
    (hz : 0 < (z (Fin.last K)).1) : Z₀ := clusterLastElem (z (Fin.last K)) hz

/-- Coverage indicator of `{|y - μhat x| ≤ t_hat z x}` at `(Fin.last K, last)`. -/
noncomputable def hierCovIndicator {K : ℕ} {X : Type*} (μhat : X → ℝ)
    (t_hat : HierarchicalData (K + 1) (X × ℝ) → X → ℝ)
    (z : HierarchicalData (K + 1) (X × ℝ)) : ℝ :=
  if h : 0 < (z (Fin.last K)).1 then
    if |(clusterLastElem (z (Fin.last K)) h).2 - μhat (clusterLastElem (z (Fin.last K)) h).1| ≤
        t_hat z (clusterLastElem (z (Fin.last K)) h).1 then 1 else 0
  else 0

/-- Weighted coverage residual `f(x_last) * (hierCovIndicator - (1 - α))`. -/
noncomputable def hierCovResidual {K : ℕ} {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (t_hat : HierarchicalData (K + 1) (X × ℝ) → X → ℝ) (f : X → ℝ)
    (z : HierarchicalData (K + 1) (X × ℝ)) : ℝ :=
  if h : 0 < (z (Fin.last K)).1 then
    let u := clusterLastElem (z (Fin.last K)) h
    f u.1 * ((if |u.2 - μhat u.1| ≤ t_hat z u.1 then (1 : ℝ) else 0) - (1 - α))
  else 0

/-- Interpolation indicator term `1{|y_last - μhat x_last| = t_hat z x_last} * |f(x_last)|`. -/
noncomputable def hierInterpTerm {K : ℕ} {X : Type*} (μhat : X → ℝ)
    (t_hat : HierarchicalData (K + 1) (X × ℝ) → X → ℝ) (f : X → ℝ)
    (z : HierarchicalData (K + 1) (X × ℝ)) : ℝ :=
  if h : 0 < (z (Fin.last K)).1 then
    let u := clusterLastElem (z (Fin.last K)) h
    if |u.2 - μhat u.1| = t_hat z u.1 then |f u.1| else 0
  else 0

private def swapWithLast {K : ℕ} (i : Fin (K + 1)) (k : ℕ) (j : Fin (k + 1)) :
    (m : ℕ) → Fin (K + 1) → Equiv.Perm (Fin m) := fun m i' ↦
  if h : m = k + 1 then
    if i' = i then Equiv.swap (Fin.cast h.symm j) ⟨k, h.symm ▸ Nat.lt_succ_self k⟩ else 1
  else 1

private theorem swapWithLast_clusterLastElem {K : ℕ} {Z₀ : Type*} (i : Fin (K + 1)) (k : ℕ)
    (j : Fin (k + 1)) (z : HierarchicalData (K + 1) Z₀) (hz : (z i).1 = k + 1) :
    clusterLastElem (withinClusterAction (swapWithLast i k j) z i) (by simp [hz]) =
      (z i).2 ⟨j.1, hz.symm ▸ j.isLt⟩ := by
  have hsw : swapWithLast i k j (z i).1 i =
      Equiv.swap (Fin.cast hz.symm j) ⟨k, hz.symm ▸ Nat.lt_succ_self k⟩ := by
    dsimp [swapWithLast]; rw [dite_eq_left hz, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  dsimp [clusterLastElem]
  rw [show (withinClusterAction (swapWithLast i k j) z i).2
      ⟨(withinClusterAction (swapWithLast i k j) z i).1 - 1, Nat.sub_lt (by simp [hz]) one_pos⟩ =
      permAction (swapWithLast i k j (z i).1 i) (z i).2
        ⟨(z i).1 - 1, Nat.sub_lt (hz ▸ Nat.succ_pos k) one_pos⟩ from rfl,
    hsw, permAction_apply, show (⟨(z i).1 - 1, Nat.sub_lt (hz ▸ Nat.succ_pos k) one_pos⟩ :
      Fin (z i).1) = ⟨k, hz.symm ▸ Nat.lt_succ_self k⟩ from Fin.ext (by simp [hz]),
    Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_right]
  exact congr_arg (z i).2 (Fin.ext (Fin.val_cast hz.symm j))

private theorem restrict_map_of_preimage_eq {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {τ : Z → Z} (hτ : Measurable τ) (hmap : Measure.map τ P = P)
    {A : Set Z} (hA : MeasurableSet A) (hpre : τ ⁻¹' A = A) :
    Measure.map τ (P.restrict A) = P.restrict A := by
  ext s hs; rw [Measure.map_apply hτ hs, Measure.restrict_apply (hτ hs),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply hτ (hs.inter hA), hmap, hpre]

private theorem clusterLastElem_congr {Z₀ : Type*} {c₁ c₂ : ClusterData Z₀} (h : c₁ = c₂)
    (h₁ : 0 < c₁.1) (h₂ : 0 < c₂.1) : clusterLastElem c₁ h₁ = clusterLastElem c₂ h₂ := by
  subst h; rfl

private theorem integrable_hierAvg_and_integral_eq {K : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (P : Measure (HierarchicalData (K + 1) Z₀))
    (hpos : ∀ᵐ z ∂P, ∀ i : Fin (K + 1), 0 < (z i).1)
    (hwithin : IsWithinClusterExchangeable P) (hbetween : IsBetweenClusterExchangeable P)
    (g : HierarchicalData (K + 1) Z₀ → Z₀ → ℝ)
    (hg_within : ∀ σ : (m : ℕ) → Fin (K + 1) → Equiv.Perm (Fin m), ∀ z x,
      g (withinClusterAction σ z) x = g z x)
    (hg_between : ∀ π : Equiv.Perm (Fin (K + 1)), ∀ z x, g (permAction π z) x = g z x)
    (htarget : HierarchicalData (K + 1) Z₀ → ℝ)
    (htarget_eq : ∀ᵐ z ∂P, ∀ hz : 0 < (z (Fin.last K)).1,
      htarget z = g z (clusterLastElem (z (Fin.last K)) hz)) (hint : Integrable htarget P) :
    Integrable (fun z : HierarchicalData (K + 1) Z₀ ↦ (1 / (K + 1 : ℝ)) *
      ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) * ∑ j : Fin (z i).1, g z ((z i).2 j)) P ∧
    (∫ z : HierarchicalData (K + 1) Z₀, (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1),
      (1 / ((z i).1 : ℝ)) * ∑ j : Fin (z i).1, g z ((z i).2 j) ∂P) = ∫ z, htarget z ∂P := by
  let target0 : HierarchicalData (K + 1) Z₀ → ℝ := fun z ↦
    if h : 0 < (z (Fin.last K)).1 then g z (clusterLastElem (z (Fin.last K)) h) else 0
  have htarget_ae : htarget =ᵐ[P] target0 := by
    filter_upwards [hpos, htarget_eq] with z hz heq
    dsimp [target0]; rw [dite_eq_left (hz (Fin.last K))]; exact heq (hz (Fin.last K))
  have hint0 : Integrable target0 P := hint.congr htarget_ae
  let lastInCluster : Fin (K + 1) → HierarchicalData (K + 1) Z₀ → ℝ := fun i z ↦
    if h : 0 < (z i).1 then g z (clusterLastElem (z i) h) else 0
  have hlast_eq : ∀ i z, lastInCluster i z =
      target0 (permAction (Equiv.swap i (Fin.last K)) z) := fun i z ↦ by
    have hp : permAction (Equiv.swap i (Fin.last K)) z (Fin.last K) = z i := by
      simp [permAction_apply]
    dsimp [lastInCluster, target0]; by_cases h1 : 0 < (z i).1
    · have hp1 : 0 < (permAction (Equiv.swap i (Fin.last K)) z (Fin.last K)).1 := by rwa [hp]
      rw [dite_eq_left h1, dite_eq_left hp1, hg_between]
      exact congr_arg _ (clusterLastElem_congr hp.symm h1 hp1)
    · rw [dite_eq_right h1, dite_eq_right (show ¬ _ by rwa [hp])]
  have hint_last : ∀ i, Integrable (lastInCluster i) P := fun i ↦
    (show lastInCluster i = target0 ∘ permAction (Equiv.swap i (Fin.last K)) from
      funext (hlast_eq i)) ▸ ((((isDistInvariant_def _ _).mp hbetween _).symm ▸
        hint0).comp_aemeasurable (measurable_permAction _).aemeasurable)
  have heq_last : ∀ i, (∫ z, lastInCluster i z ∂P) = ∫ z, target0 z ∂P := fun i ↦ by
    simp_rw [hlast_eq i]; exact hbetween.integral_comp (Equiv.swap i (Fin.last K))
      (measurable_permAction _).aemeasurable hint0.aestronglyMeasurable
  let avgCluster : Fin (K + 1) → HierarchicalData (K + 1) Z₀ → ℝ := fun i z ↦
    (1 / ((z i).1 : ℝ)) * ∑ j : Fin (z i).1, g z ((z i).2 j)
  have hcluster : ∀ i : Fin (K + 1),
      Integrable (avgCluster i) P ∧ (∫ z, avgCluster i z ∂P) = ∫ z, target0 z ∂P := fun i ↦ by
    let A : ℕ → Set (HierarchicalData (K + 1) Z₀) := fun k ↦ {z | (z i).1 = k + 1}
    have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
      ((measurable_pi_apply i).comp measurable_clusterSizes) (measurableSet_singleton (k + 1))
    have hAd : Pairwise (Function.onFun Disjoint A) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (Nat.succ.inj (hz₁.symm.trans hz₂))
    have hrestrict : P.restrict (⋃ k, A k) = P := Measure.restrict_eq_self_of_ae_mem <| by
      filter_upwards [hpos] with z hz
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hz i).ne'; exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have hswap_map : ∀ k (j : Fin (k + 1)), Measure.map
        (withinClusterAction (swapWithLast i k j)) (P.restrict (A k)) = P.restrict (A k) :=
      fun k j ↦ restrict_map_of_preimage_eq (measurable_withinClusterAction _) (hwithin _)
        (hAm k) (by ext z; simp [A])
    have hcomp_int : ∀ {φ : HierarchicalData (K + 1) Z₀ → ℝ}, Integrable φ P → ∀ k
        (j : Fin (k + 1)), Integrable (fun z ↦ φ (withinClusterAction (swapWithLast i k j) z))
          (P.restrict (A k)) := fun hφ k j ↦
      (show Integrable _ (Measure.map (withinClusterAction (swapWithLast i k j))
          (P.restrict (A k))) from by rw [hswap_map k j]; exact hφ.integrableOn).comp_aemeasurable
        (measurable_withinClusterAction _).aemeasurable
    have hcomp_eq : ∀ {φ : HierarchicalData (K + 1) Z₀ → ℝ}, Integrable φ P → ∀ k
        (j : Fin (k + 1)), (∫ z in A k, φ (withinClusterAction (swapWithLast i k j) z) ∂P) =
          ∫ z in A k, φ z ∂P := fun hφ k j ↦ by
      have hm := integral_map (μ := P.restrict (A k))
        (measurable_withinClusterAction _).aemeasurable
        (show Integrable _ _ from by rw [hswap_map k j]; exact hφ.integrableOn).aestronglyMeasurable
      rw [hswap_map k j] at hm; exact hm.symm
    have h_eqOn : ∀ k : ℕ, Set.EqOn (avgCluster i) (fun z ↦ (1 / (k + 1 : ℝ)) *
        ∑ j : Fin (k + 1), lastInCluster i (withinClusterAction (swapWithLast i k j) z))
        (A k) := fun k z hz ↦ by
      have hzk : (z i).1 = k + 1 := hz; dsimp [avgCluster]
      rw [Fintype.sum_equiv (Fin.castOrderIso hzk).toEquiv (fun j ↦ g z ((z i).2 j))
        (fun j ↦ g z ((z i).2 ⟨j.1, hzk.symm ▸ j.isLt⟩))
        (fun _ ↦ congr_arg (fun x ↦ g z ((z i).2 x)) (Fin.ext rfl)),
        show (1 / ((z i).1 : ℝ)) = 1 / (k + 1 : ℝ) by rw [hzk]; push_cast; rfl]
      refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      dsimp [lastInCluster]; rw [dite_eq_left (show 0 < _ by simp [hzk]), hg_within,
        swapWithLast_clusterLastElem i k j z hzk]
    have hAk_int : ∀ k, IntegrableOn (avgCluster i) (A k) P := fun k ↦ IntegrableOn.congr_fun
      ((integrable_finsetSum Finset.univ fun j _ ↦ hcomp_int (hint_last i) k j).const_mul _)
      (fun _ hz ↦ (h_eqOn k hz).symm) (hAm k)
    have havg_const : ∀ {φ : HierarchicalData (K + 1) Z₀ → ℝ}, Integrable φ P → ∀ k,
        (∫ z in A k, (1 / (k + 1 : ℝ)) * ∑ j : Fin (k + 1),
          φ (withinClusterAction (swapWithLast i k j) z) ∂P) = ∫ z in A k, φ z ∂P := fun hφ k ↦ by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hcomp_int hφ k j]
      simp_rw [hcomp_eq hφ k _, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    have hAk_norm : ∀ k, (∫ z in A k, ‖avgCluster i z‖ ∂P) ≤
        ∫ z in A k, ‖lastInCluster i z‖ ∂P := fun k ↦ by
      rw [setIntegral_congr_fun (hAm k) fun _ hz ↦ congr_arg norm (h_eqOn k hz)]
      refine (integral_mono (IntegrableOn.congr_fun (hAk_int k) (fun _ hz ↦ h_eqOn k hz)
        (hAm k)).norm ((integrable_finsetSum Finset.univ fun j _ ↦
          hcomp_int (hint_last i).norm k j).const_mul _) fun z ↦ ?_).trans_eq
        (havg_const (hint_last i).norm k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hint_union : IntegrableOn (avgCluster i) (⋃ k, A k) P :=
      integrableOn_iUnion_of_summable_integral_norm hAk_int <|
        Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hAk_norm
          (hasSum_integral_iUnion hAm hAd (hint_last i).norm.integrableOn).summable
    have hint_avg : Integrable (avgCluster i) P := by
      change Integrable (avgCluster i) (P.restrict (⋃ k, A k)) at hint_union
      rwa [hrestrict] at hint_union
    exact ⟨hint_avg, by rw [← hrestrict, integral_iUnion hAm hAd hint_union, tsum_congr fun k ↦
      (setIntegral_congr_fun (hAm k) (h_eqOn k)).trans (havg_const (hint_last i) k),
      ← integral_iUnion hAm hAd (hint_last i).integrableOn, hrestrict, heq_last i]⟩
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ (hcluster i).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hcluster i).1]
  simp_rw [(hcluster _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_congr_ae htarget_ae]; push_cast; field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]

/-- General weighted near-conditional coverage bound on variable-length two-layer exchangeable data
for arbitrary pointwise feature and score maps. -/
theorem hier_weighted_near_conditional_coverage {K : ℕ} {Z₀ W : Type*}
    [MeasurableSpace Z₀] (P : Measure (HierarchicalData (K + 1) Z₀))
    (hpos : ∀ᵐ z ∂P, ∀ i : Fin (K + 1), 0 < (z i).1)
    (feat : Z₀ → W) (score : Z₀ → ℝ) (α : ℝ) {R : (W → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hwithin : IsWithinClusterExchangeable P) (hbetween : IsBetweenClusterExchangeable P)
    {t_hat : HierarchicalData (K + 1) Z₀ → W → ℝ}
    (ht_within : ∀ σ : (m : ℕ) → Fin (K + 1) → Equiv.Perm (Fin m), ∀ z,
      t_hat (withinClusterAction σ z) = t_hat z)
    (ht_between : ∀ π : Equiv.Perm (Fin (K + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, (∀ i : Fin (K + 1), 0 < (z i).1) → ∀ t : W → ℝ,
      (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
        ∑ j : Fin (z i).1, pinballLoss α (t_hat z (feat ((z i).2 j))) (score ((z i).2 j)) +
          R (t_hat z) ≤
      (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
        ∑ j : Fin (z i).1, pinballLoss α (t (feat ((z i).2 j))) (score ((z i).2 j)) + R t)
    (f : W → ℝ) (res : HierarchicalData (K + 1) Z₀ → ℝ)
    (hres_eq : ∀ᵐ z ∂P, ∀ hz : 0 < (z (Fin.last K)).1, let u := clusterLastElem (z (Fin.last K)) hz
      res z = f (feat u) * ((if score u ≤ t_hat z (feat u) then (1 : ℝ) else 0) - (1 - α)))
    (itp : HierarchicalData (K + 1) Z₀ → ℝ)
    (hitp_eq : ∀ᵐ z ∂P, ∀ hz : 0 < (z (Fin.last K)).1, let u := clusterLastElem (z (Fin.last K)) hz
      itp z = if score u = t_hat z (feat u) then |f (feat u)| else 0)
    (hres_int : Integrable res P) (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable itp P) :
    |∫ z, res z ∂P| ≤ penaltyError P R t_hat f + ∫ z, itp z ∂P := by
  let g_res : HierarchicalData (K + 1) Z₀ → Z₀ → ℝ := fun z u ↦
    f (feat u) * ((if score u ≤ t_hat z (feat u) then (1 : ℝ) else 0) - (1 - α))
  let g_itp : HierarchicalData (K + 1) Z₀ → Z₀ → ℝ := fun z u ↦
    if score u = t_hat z (feat u) then |f (feat u)| else 0
  have hres := integrable_hierAvg_and_integral_eq P hpos hwithin hbetween g_res
    (fun σ z u ↦ by dsimp [g_res]; rw [ht_within])
    (fun π z u ↦ by dsimp [g_res]; rw [ht_between]) res hres_eq hres_int
  have hitp := integrable_hierAvg_and_integral_eq P hpos hwithin hbetween g_itp
    (fun σ z u ↦ by dsimp [g_itp]; rw [ht_within])
    (fun π z u ↦ by dsimp [g_itp]; rw [ht_between]) itp hitp_eq hitp_int
  have hpt : ∀ᵐ z ∂P, |(1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
      ∑ j : Fin (z i).1, g_res z ((z i).2 j) + dirDeriv R (t_hat z) f| ≤
      (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
        ∑ j : Fin (z i).1, g_itp z ((z i).2 j) := by
    filter_upwards [hpos] with z hz
    let ι := Σ i : Fin (K + 1), Fin (z i).1
    let w : ι → ℝ := fun p ↦ (1 / (K + 1 : ℝ)) * (1 / ((z p.1).1 : ℝ))
    let o : ι → W := fun p ↦ feat ((z p.1).2 p.2); let s : ι → ℝ := fun p ↦ score ((z p.1).2 p.2)
    have hbd := abs_sum_pinball_first_order_add_dirDeriv_le (α := α) (w := w)
      (fun p ↦ by dsimp [w]; positivity) o s (hR.hasDirectionalDeriv (t_hat z) f) fun ε ↦ by
        have hmin := ht_min z hz (t_hat z + ε • f); rw [Fintype.sum_sigma, Fintype.sum_sigma]
        simpa only [w, o, s, one_div, Finset.mul_sum, mul_assoc, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] using hmin
    rw [show (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
        ∑ j : Fin (z i).1, g_res z ((z i).2 j) =
        ∑ p : ι, w p * (f (o p) * (α - if t_hat z (o p) < s p then 1 else 0)) by
      rw [Fintype.sum_sigma, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g_res, w, o, s]; rw [mul_assoc (1 / (K + 1 : ℝ))]; congr 2
      split_ifs with h1 h2 <;> [linarith; ring; ring; linarith],
      show (1 / (K + 1 : ℝ)) * ∑ i : Fin (K + 1), (1 / ((z i).1 : ℝ)) *
        ∑ j : Fin (z i).1, g_itp z ((z i).2 j) =
        ∑ p : ι, w p * (if s p = t_hat z (o p) then |f (o p)| else 0) by
      rw [Fintype.sum_sigma, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp [g_itp, w, o, s]; ring]; exact hbd
  have hsum_bd : |(∫ z, res z ∂P) + ∫ z, dirDeriv R (t_hat z) f ∂P| ≤ ∫ z, itp z ∂P := by
    rw [← hres.2, ← integral_add hres.1 hdir_int, ← hitp.2]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae (hres.1.add hdir_int).norm hitp.1 hpt)
  have h1 := abs_add_le ((∫ z, res z ∂P) + ∫ z, dirDeriv R (t_hat z) f ∂P)
    (-(∫ z, dirDeriv R (t_hat z) f ∂P))
  rw [add_neg_cancel_right, abs_neg] at h1; rw [penaltyError_def]; linarith

/-- Near-conditional coverage for heterogeneous-size hierarchical supervised learning under
Assumptions 4.1–4.3. -/
theorem hierarchical_heterogeneous_near_conditional_coverage {K : ℕ} {X : Type*}
    [MeasurableSpace X] (P : Measure (HierarchicalData (K + 1) (X × ℝ)))
    (hpos : ∀ᵐ z ∂P, ∀ i : Fin (K + 1), 0 < (z i).1)
    (μhat : X → ℝ) (α : ℝ) {R : (X → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hwithin : IsWithinClusterExchangeable P) (hbetween : IsBetweenClusterExchangeable P)
    {t_hat : HierarchicalData (K + 1) (X × ℝ) → X → ℝ}
    (ht_within : ∀ σ : (m : ℕ) → Fin (K + 1) → Equiv.Perm (Fin m), ∀ z,
      t_hat (withinClusterAction σ z) = t_hat z)
    (ht_between : ∀ π : Equiv.Perm (Fin (K + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, (∀ i : Fin (K + 1), 0 < (z i).1) → ∀ t : X → ℝ,
      hierarchicalDataWeightedObj μhat α R z (t_hat z) ≤
        hierarchicalDataWeightedObj μhat α R z t) (f : X → ℝ)
    (hres_int : Integrable (hierCovResidual μhat α t_hat f) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (hierInterpTerm μhat t_hat f) P) :
    |∫ z, hierCovResidual μhat α t_hat f z ∂P| ≤
      penaltyError P R t_hat f + ∫ z, hierInterpTerm μhat t_hat f z ∂P :=
  hier_weighted_near_conditional_coverage P hpos Prod.fst (fun u ↦ |u.2 - μhat u.1|) α hR
    hwithin hbetween ht_within ht_between
    (fun z hz t ↦ by simpa only [hierarchicalDataWeightedObj_def] using ht_min z hz t) f
    (hierCovResidual μhat α t_hat f)
    (Filter.Eventually.of_forall fun z hz ↦ by dsimp [hierCovResidual]; split_ifs <;> rfl)
    (hierInterpTerm μhat t_hat f)
    (Filter.Eventually.of_forall fun z hz ↦ by dsimp [hierInterpTerm]; split_ifs <;> rfl)
    hres_int hdir_int hitp_int

/-- Counterexample showing why conditioning on fixed heterogeneous cluster sizes `(1, 2)` breaks
`IsBetweenClusterExchangeable` and invalidates the weighted conformal coverage inequality under
`IsWithinClusterExchangeable` alone. -/
theorem exists_heterogeneous_fixedSize_counterexample :
    let z₀ : HierarchicalData 2 (Unit × ℝ) := ![⟨1, ![(() , 0)]⟩, ⟨2, ![(() , 1), (() , 1)]⟩]
    let P : Measure (HierarchicalData 2 (Unit × ℝ)) := Measure.dirac z₀
    let μhat : Unit → ℝ := fun _ ↦ 0; let R : (Unit → ℝ) → ℝ := fun _ ↦ 0
    let t_hat : HierarchicalData 2 (Unit × ℝ) → Unit → ℝ := fun _ _ ↦ 1 / 2
    let f : Unit → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, clusterSizes z = ![1, 2]) ∧
      IsWithinClusterExchangeable P ∧ ¬ IsBetweenClusterExchangeable P ∧
      (∀ z : HierarchicalData 2 (Unit × ℝ), ∀ t : Unit → ℝ,
        hierarchicalDataWeightedObj μhat (1 / 2) R z₀ (t_hat z) ≤
          hierarchicalDataWeightedObj μhat (1 / 2) R z₀ t) ∧
      penaltyError P R t_hat f + ∫ z, hierInterpTerm μhat t_hat f z ∂P <
        |∫ z, hierCovResidual μhat (1 / 2) t_hat f z ∂P| := by
  intro z₀ P μhat R t_hat f
  have : MeasurableSingletonClass (HierarchicalData 2 (Unit × ℝ)) := ⟨measurableSet_singleton_hier⟩
  refine ⟨inferInstance, (ae_dirac_iff (measurableSet_eq_fun measurable_clusterSizes
      measurable_const)).mpr (by decide), fun σ ↦ ?_, fun hbet ↦ ?_, fun z t ↦ ?_, ?_⟩
  · suffices hfix : withinClusterAction σ z₀ = z₀ by
      rw [Measure.map_dirac' (measurable_withinClusterAction σ), hfix]
    funext i; rw [withinClusterAction_apply]; fin_cases i
    · refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      have h0 : ∀ a b : Fin (z₀ 0).1, a = b := fun a b ↦
        Fin.ext (by have := a.isLt; have := b.isLt; dsimp [z₀] at *; omega)
      simp [permAction_apply, h0 _ j]
    · refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      have h1 : ∀ k : Fin (z₀ 1).1, (z₀ 1).2 k = ((), 1) := fun ⟨k, hk⟩ ↦ by
        dsimp [z₀] at hk; interval_cases k <;> rfl
      simp [permAction_apply, h1]
  · have hs : MeasurableSet ({z : HierarchicalData 2 (Unit × ℝ) | (z 0).1 = 1}) :=
      ((measurable_pi_apply 0).comp measurable_clusterSizes) (measurableSet_singleton 1)
    have hval := congr_arg (fun μ : Measure _ ↦ μ {z | (z 0).1 = 1})
      ((isDistInvariant_def _ _).mp hbet (Equiv.swap 0 1))
    rw [Measure.map_apply (measurable_permAction _) hs,
      Measure.dirac_apply' _ (hs.preimage (measurable_permAction _)), Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem (by simp [z₀, permAction_apply]),
      Set.indicator_of_mem (by simp [z₀])] at hval; norm_num at hval
  · have hobj : ∀ t' : Unit → ℝ, hierarchicalDataWeightedObj μhat (1 / 2) R z₀ t' =
        (1 / 2 : ℝ) * (pinballLoss (1 / 2) (t' ()) 0 + pinballLoss (1 / 2) (t' ()) 1) := fun t' ↦ by
      rw [hierarchicalDataWeightedObj_def, Fin.sum_univ_two,
        sum_fin_eq_one (rfl : (z₀ 0).1 = 1), sum_fin_eq_two (rfl : (z₀ 1).1 = 2)]
      simp [z₀, μhat, R]; ring
    have hpin : ∀ u s : ℝ, pinballLoss (1 / 2) u s = (1 / 2) * |u - s| := fun u s ↦ by
      rcases le_total u s with h | h
      · rw [pinballLoss_eq_of_le _ _ _ h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [pinballLoss_eq_of_ge _ _ _ h, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [hobj (t_hat z), hobj t, hpin, hpin, hpin, hpin]
    have htri := abs_sub_le (0 : ℝ) (t ()) 1
    rw [abs_sub_comm (0 : ℝ)] at htri; dsimp [t_hat]; norm_num at *; linarith
  · rw [penaltyError_zero, zero_add, integral_dirac, integral_dirac]
    simp [hierInterpTerm, hierCovResidual, clusterLastElem, t_hat, f, z₀, μhat]; norm_num

private theorem sum_measure_eval {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Non-degenerate intended-domain joint non-vacuity witness for
`hierarchical_heterogeneous_near_conditional_coverage` with genuine random heterogeneous cluster
sizes `{1, 2}`, non-trivial quadratic regularizer, non-constant `t_hat`, and non-constant `f`. -/
theorem exists_hierarchical_supervised_joint_witness :
    let cand : Fin 3 → ClusterData (Bool × ℝ) :=
      ![⟨1, ![((false : Bool), (0 : ℝ))]⟩,
        ⟨2, ![((false : Bool), (0 : ℝ)), ((true : Bool), (1 : ℝ))]⟩,
        ⟨2, ![((true : Bool), (1 : ℝ)), ((false : Bool), (0 : ℝ))]⟩]
    let atom : Fin 3 × Fin 3 → HierarchicalData 2 (Bool × ℝ) := fun p ↦ ![cand p.1, cand p.2]
    let P : Measure (HierarchicalData 2 (Bool × ℝ)) :=
      (9 : ℝ≥0∞)⁻¹ • ∑ p : Fin 3 × Fin 3, Measure.dirac (atom p)
    let μhat : Bool → ℝ := fun _ ↦ 0
    let R : (Bool → ℝ) → ℝ := fun t ↦ (t true) ^ 2 + (t false) ^ 2
    let f : Bool → ℝ := fun b ↦ if b then 2 else -1
    ∃ t_hat : HierarchicalData 2 (Bool × ℝ) → Bool → ℝ,
      IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, ∀ i : Fin 2, 0 < (z i).1) ∧
      0 < P {z : HierarchicalData 2 (Bool × ℝ) | (z 0).1 ≠ (z 1).1} ∧
      (∃ z₁ z₂ : HierarchicalData 2 (Bool × ℝ), t_hat z₁ ≠ t_hat z₂) ∧ f true ≠ f false ∧
      IsConvexDirDiff R ∧ IsWithinClusterExchangeable P ∧ IsBetweenClusterExchangeable P ∧
      (∀ σ : (m : ℕ) → Fin 2 → Equiv.Perm (Fin m), ∀ z,
        t_hat (withinClusterAction σ z) = t_hat z) ∧
      (∀ π : Equiv.Perm (Fin 2), ∀ z, t_hat (permAction π z) = t_hat z) ∧
      (∀ z : HierarchicalData 2 (Bool × ℝ), (∀ i : Fin 2, 0 < (z i).1) → ∀ t : Bool → ℝ,
        hierarchicalDataWeightedObj μhat (1 / 2) R z (t_hat z) ≤
          hierarchicalDataWeightedObj μhat (1 / 2) R z t) ∧
      |∫ z, hierCovResidual μhat (1 / 2) t_hat f z ∂P| ≤
        penaltyError P R t_hat f + ∫ z, hierInterpTerm μhat t_hat f z ∂P := by
  classical
  intro cand atom P μhat R f
  have hsing := measurableSet_singleton_hier (K := 2) (Z₀ := Bool × ℝ)
  have : MeasurableSingletonClass (HierarchicalData 2 (Bool × ℝ)) := ⟨hsing⟩
  have hex_min : ∀ z : HierarchicalData 2 (Bool × ℝ), ∃ t₀ : Bool → ℝ, ∀ t : Bool → ℝ,
      hierarchicalDataWeightedObj μhat (1 / 2) R z t₀ ≤
        hierarchicalDataWeightedObj μhat (1 / 2) R z t := fun z ↦ by
    let F : (Bool → ℝ) → ℝ := hierarchicalDataWeightedObj μhat (1 / 2) R z
    have hlb : ∀ t : Bool → ℝ, (t true) ^ 2 + (t false) ^ 2 ≤ F t := fun t ↦ by
      dsimp only [F, R]; rw [hierarchicalDataWeightedObj_def]; exact le_add_of_nonneg_left
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ pinballLoss_nonneg (by norm_num) (by norm_num) _ _)))
    have hF0 : 0 ≤ F 0 := by simpa using hlb 0
    have hcont : Continuous F := by
      change Continuous (fun t ↦ hierarchicalDataWeightedObj μhat (1 / 2) R z t)
      simp_rw [hierarchicalDataWeightedObj_def, pinballLoss_def]; dsimp only [R]; fun_prop
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_closedBall (0 : Bool → ℝ) (F 0 + 1)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont.continuousOn
    refine ⟨t₀, fun t ↦ ?_⟩
    by_cases hmem : t ∈ Metric.closedBall (0 : Bool → ℝ) (F 0 + 1)
    · exact ht₀ hmem
    · obtain ⟨b, hbr⟩ : ∃ b : Bool, F 0 + 1 < |t b| := by
        by_contra hn; push Not at hn; exact hmem (Metric.mem_closedBall.mpr (dist_zero_right t ▸
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦
            by rw [Real.norm_eq_abs]; exact hn b))
      have := sq_abs (t b); have := hlb t
      cases b <;> exact (ht₀ (Metric.mem_closedBall_self (by positivity))).trans
        (by nlinarith [sq_nonneg (t true), sq_nonneg (t false)])
  let t_hat : HierarchicalData 2 (Bool × ℝ) → Bool → ℝ := fun z ↦
    if h : ∃ t₀ : Bool → ℝ, ∀ t, hierarchicalDataWeightedObj μhat (1 / 2) R z t₀ ≤
        hierarchicalDataWeightedObj μhat (1 / 2) R z t then Classical.choose h else 0
  have ht_min : ∀ z t, hierarchicalDataWeightedObj μhat (1 / 2) R z (t_hat z) ≤
      hierarchicalDataWeightedObj μhat (1 / 2) R z t := fun z t ↦ by
    dsimp only [t_hat]; split_ifs with h
    · exact Classical.choose_spec h t
    · exact absurd (hex_min z) h
  have hobj_within : ∀ σ (z : HierarchicalData 2 (Bool × ℝ)),
      hierarchicalDataWeightedObj μhat (1 / 2) R (withinClusterAction σ z) =
        hierarchicalDataWeightedObj μhat (1 / 2) R z := fun σ z ↦ by
    ext t; rw [hierarchicalDataWeightedObj_def, hierarchicalDataWeightedObj_def]; congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [withinClusterAction_apply]; congr 1
    exact Fintype.sum_equiv (σ (z i).1 i)⁻¹ _ _ fun j ↦ by simp [permAction_apply]
  have hobj_between : ∀ π (z : HierarchicalData 2 (Bool × ℝ)),
      hierarchicalDataWeightedObj μhat (1 / 2) R (permAction π z) =
        hierarchicalDataWeightedObj μhat (1 / 2) R z := fun π z ↦ by
    ext t; rw [hierarchicalDataWeightedObj_def, hierarchicalDataWeightedObj_def]
    congr 2; exact Fintype.sum_equiv π⁻¹ _ _ fun i ↦ by rw [permAction_apply]
  have hP_eval : ∀ S, P S = (9 : ℝ≥0∞)⁻¹ * ∑ p : Fin 3 × Fin 3, Measure.dirac (atom p) S :=
    fun S ↦ by dsimp [P]; rw [smul_apply, smul_eq_mul, sum_measure_eval]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have hc : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
    rw [hP_eval]; simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hpos : ∀ᵐ z ∂P, ∀ i : Fin 2, 0 < (z i).1 := by
    rw [ae_iff, hP_eval]
    have hp : ∀ p : Fin 3 × Fin 3, ∀ i : Fin 2, 0 < (atom p i).1 := fun ⟨a, b⟩ i ↦ by
      dsimp [atom, cand]; fin_cases a <;> fin_cases b <;> fin_cases i <;> decide
    rw [Finset.sum_eq_zero fun p _ ↦ measure_mono_null (t := ({atom p}ᶜ : Set _))
      (fun z hz hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hz (hp p))
      (by rw [Measure.dirac_apply' _ (hsing _).compl]; simp)]; simp
  have hhet : 0 < P {z : HierarchicalData 2 (Bool × ℝ) | (z 0).1 ≠ (z 1).1} := by
    have hm : MeasurableSet {z : HierarchicalData 2 (Bool × ℝ) | (z 0).1 ≠ (z 1).1} :=
      (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_clusterSizes)
        ((measurable_pi_apply 1).comp measurable_clusterSizes)).compl
    have h01 : Measure.dirac (atom (0, 1))
        {z : HierarchicalData 2 (Bool × ℝ) | (z 0).1 ≠ (z 1).1} = 1 := by
      rw [Measure.dirac_apply' _ hm]; simp [atom, cand]
    have hle : (1 : ℝ≥0∞) ≤ ∑ p : Fin 3 × Fin 3, Measure.dirac (atom p)
        {z : HierarchicalData 2 (Bool × ℝ) | (z 0).1 ≠ (z 1).1} := by
      simpa [h01] using Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 ↦
        Measure.dirac (atom p) {z : HierarchicalData 2 (Bool × ℝ) | (z 0).1 ≠ (z 1).1})
        (fun _ _ ↦ by positivity) (Finset.mem_univ (0, 1))
    rw [hP_eval]
    exact lt_of_lt_of_le (b := (9 : ℝ≥0∞)⁻¹) (by norm_num) (by simpa using mul_le_mul_right hle _)
  have ht_nontriv : ∃ z₁ z₂ : HierarchicalData 2 (Bool × ℝ), t_hat z₁ ≠ t_hat z₂ := by
    refine ⟨atom (0, 0), atom (1, 1), fun heq ↦ ?_⟩
    have hobj0 : ∀ t' : Bool → ℝ, hierarchicalDataWeightedObj μhat (1 / 2) R (atom (0, 0)) t' =
        pinballLoss (1 / 2) (t' false) 0 + ((t' true) ^ 2 + (t' false) ^ 2) := fun t' ↦ by
      rw [hierarchicalDataWeightedObj_def, Fin.sum_univ_two,
        sum_fin_eq_one (by decide : (atom (0, 0) 0).1 = 1),
        sum_fin_eq_one (by decide : (atom (0, 0) 1).1 = 1)]; simp [atom, cand, μhat, R]; ring
    have h0 := ht_min (atom (0, 0)) (fun b ↦ if b then 0 else t_hat (atom (0, 0)) false)
    rw [hobj0, hobj0] at h0; simp only [↓reduceIte, Bool.false_eq_true] at h0
    have htrue0 : t_hat (atom (0, 0)) true = 0 := by
      nlinarith [sq_nonneg (t_hat (atom (0, 0)) true)]
    have hobj1 : ∀ t' : Bool → ℝ, hierarchicalDataWeightedObj μhat (1 / 2) R (atom (1, 1)) t' =
        (1 / 2) * (pinballLoss (1 / 2) (t' false) 0 + pinballLoss (1 / 2) (t' true) 1) +
          ((t' true) ^ 2 + (t' false) ^ 2) := fun t' ↦ by
      rw [hierarchicalDataWeightedObj_def, Fin.sum_univ_two,
        sum_fin_eq_two (by decide : (atom (1, 1) 0).1 = 2),
        sum_fin_eq_two (by decide : (atom (1, 1) 1).1 = 2)]; simp [atom, cand, μhat, R]; ring
    have h1 := ht_min (atom (1, 1)) (fun b ↦ if b then 1 / 8 else t_hat (atom (1, 1)) false)
    rw [hobj1, hobj1, show t_hat (atom (1, 1)) true = 0 from heq ▸ htrue0] at h1
    simp only [↓reduceIte, Bool.false_eq_true] at h1
    rw [show pinballLoss (1 / 2) 0 1 = 1 / 2 by
        rw [pinballLoss_eq_of_le _ _ _ zero_le_one]; norm_num,
      show pinballLoss (1 / 2) (1 / 8) 1 = 7 / 16 by
        rw [pinballLoss_eq_of_le _ _ _ (by norm_num)]; norm_num] at h1; linarith
  have hmap_equiv : ∀ (τ : HierarchicalData 2 (Bool × ℝ) → HierarchicalData 2 (Bool × ℝ)),
      Measurable τ → ∀ e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3, (∀ p, τ (atom p) = atom (e p)) →
        Measure.map τ P = P := fun τ hτ e he ↦ by
    ext s hs; rw [Measure.map_apply hτ hs, hP_eval, hP_eval]; congr 1
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rw [Measure.dirac_apply' _ (hs.preimage hτ), Measure.dirac_apply' _ hs,
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, he p]
    by_cases hp : atom (e p) ∈ s <;> simp [hp]
  have hperm2 : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have hwithin : IsWithinClusterExchangeable P := fun σ ↦ by
    let sw : Equiv.Perm (Fin 2) → Equiv.Perm (Fin 3) := fun τ ↦
      if τ = 1 then 1 else Equiv.swap 1 2
    refine hmap_equiv (withinClusterAction σ) (measurable_withinClusterAction σ)
      (Equiv.prodCongr (sw (σ 2 0)) (sw (σ 2 1))) fun ⟨a, b⟩ ↦ funext fun i ↦ ?_
    have hcand : ∀ i' c, (⟨(cand c).1, permAction (σ (cand c).1 i') (cand c).2⟩ :
        ClusterData (Bool × ℝ)) = cand (sw (σ 2 i') c) := fun i' c ↦ by
      have hsw2 : ∀ x y : Bool × ℝ,
          (⟨2, permAction (Equiv.swap 0 1) ![x, y]⟩ : ClusterData (Bool × ℝ)) = ⟨2, ![y, x]⟩ :=
        fun x y ↦ Sigma.ext rfl (heq_of_eq (funext fun j ↦ by
          fin_cases j <;> simp [permAction_apply]))
      rcases hperm2 (σ 2 i') with h | h
      · fin_cases c <;> simp [cand, sw, h, show σ 1 i' = 1 from Subsingleton.elim _ _]
      · dsimp [sw]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by rw [h]; decide)]; fin_cases c
        · simp [cand, show σ 1 i' = 1 from Subsingleton.elim _ _,
            show Equiv.swap (1 : Fin 3) 2 0 = 0 from by decide]
        · simpa [cand, h, show Equiv.swap (1 : Fin 3) 2 1 = 2 from by decide] using
            hsw2 (false, 0) (true, 1)
        · simpa [cand, h, show Equiv.swap (1 : Fin 3) 2 2 = 1 from by decide] using
            hsw2 (true, 1) (false, 0)
    rw [withinClusterAction_apply]; fin_cases i <;> simpa [atom] using hcand _ _
  have hbetween : IsBetweenClusterExchangeable P := by
    rw [isBetweenClusterExchangeable_def, isDistInvariant_def]; intro π
    rcases hperm2 π with rfl | rfl
    · simp [show (permAction (1 : Equiv.Perm (Fin 2)) :
        HierarchicalData 2 (Bool × ℝ) → HierarchicalData 2 (Bool × ℝ)) = id from
        funext permAction_one]
    · exact hmap_equiv (permAction (Equiv.swap 0 1)) (measurable_permAction _)
        (Equiv.prodComm (Fin 3) (Fin 3)) fun ⟨a, b⟩ ↦ by
        funext i; fin_cases i <;> simp [atom, permAction_apply]
  have h_int : ∀ φ : HierarchicalData 2 (Bool × ℝ) → ℝ, Integrable φ P := fun φ ↦
    (Finset.sum_induction (fun p ↦ Measure.dirac (atom p)) (fun μ ↦ Integrable φ μ)
      (fun _ _ h₁ h₂ ↦ h₁.add_measure h₂) integrable_zero_measure fun p _ ↦
      integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hR : IsConvexDirDiff R := by
    simpa [R] using isConvexDirDiff_weightedSqNorm (fun _ : Bool ↦ zero_le_one) id
  have ht_within : ∀ σ z, t_hat (withinClusterAction σ z) = t_hat z := fun σ z ↦ by
    dsimp [t_hat]; rw [hobj_within]
  have ht_between : ∀ π z, t_hat (permAction π z) = t_hat z := fun π z ↦ by
    dsimp [t_hat]; rw [hobj_between]
  exact ⟨t_hat, hP_prob, hpos, hhet, ht_nontriv, by simp [f]; norm_num, hR, hwithin, hbetween,
    ht_within, ht_between, fun z _ t ↦ ht_min z t,
    hierarchical_heterogeneous_near_conditional_coverage P hpos μhat (1 / 2) hR hwithin hbetween
      ht_within ht_between (fun z _ ↦ ht_min z) f (h_int _) (h_int _) (h_int _)⟩

end Papers.arxiv_2605_17934
