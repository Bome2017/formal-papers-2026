module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.CoarsenedTrees

import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Infinite-Horizon Coarsened Measures, Inclusions, and Borelianity

This module constructs infinite-horizon coarsened tree measures via Ionescu–Tulcea
(`seqCoarseMeasure`), proves the coarsened hypothesis inclusions `bar ℋ_{Φ, S}^T ⊆ ℋ_{Φ, S}^T`
and `bar ℋ_{Φ, S}^∞ ⊆ ℋ_{Φ, S}^∞` (`lemma:coarse`), and proves that the finite tree parameter
space `Θ_T` is Borel and standard Borel when `S` is Borel convex (`lemma:ThBor`).

## Main declarations

- `Papers.arxiv_2606_06769.InfTreeNode`, `Papers.arxiv_2606_06769.InfTreeNonRoot`,
  `Papers.arxiv_2606_06769.InfTreeInternal`, `Papers.arxiv_2606_06769.infTreeChild`,
  `Papers.arxiv_2606_06769.infTreeTrace`, `Papers.arxiv_2606_06769.infTreeRestrict`,
  `Papers.arxiv_2606_06769.InfTreeParam`: infinite `d`-ary tree parameterization `Θ_∞`.
- `Papers.arxiv_2606_06769.seqCoarseMeasure`, `Papers.arxiv_2606_06769.seqCoarseHyp`,
  `Papers.arxiv_2606_06769.seqCoarseMeasure_map_seqPrefix`: infinite coarsened measures `Q_θ`
  and finite-horizon marginals.
- `Papers.arxiv_2606_06769.finTreeMeasure_mem_finCondHyp`,
  `Papers.arxiv_2606_06769.finCoarseHyp_subset_finCondHyp`,
  `Papers.arxiv_2606_06769.seqCoarseMeasure_mem_condHyp`,
  `Papers.arxiv_2606_06769.seqCoarseHyp_subset_condHyp`: coarsened inclusions (`lemma:coarse`).
- `Papers.arxiv_2606_06769.measurableSet_finTreeParamSet`,
  `Papers.arxiv_2606_06769.standardBorelSpace_finTreeParamSet`: Borelianity (`lemma:ThBor`).

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Appendix F.1 (`Coarsened hypotheses`): `seqCoarseMeasure`, `seqCoarseHyp`,
  `finCoarseHyp_subset_finCondHyp`, `seqCoarseHyp_subset_condHyp` (`lemma:coarse`),
  `measurableSet_finTreeParamSet` (`lemma:ThBor`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Infinite `d`-ary Tree Carriers and Ionescu–Tulcea Laws -/

section InfiniteTrees

variable {X : Type*} {d m : ℕ}

/-- Nodes of the infinite `d`-ary tree (`𝕋_∞`), indexed by depth `s : ℕ`. -/
abbrev InfTreeNode (d : ℕ) : Type := Σ s : ℕ, Fin s → Fin d
/-- Non-root nodes of the infinite `d`-ary tree (`𝒱_∞`). -/
abbrev InfTreeNonRoot (d : ℕ) : Type := Σ s : ℕ, Fin (s + 1) → Fin d
/-- Internal nodes of the infinite `d`-ary tree (`ℐ_∞`). -/
abbrev InfTreeInternal (d : ℕ) : Type := Σ s : ℕ, Fin s → Fin d

/-- `j`-th child of an internal node `u : InfTreeInternal d` inside `InfTreeNonRoot d`. -/
@[expose] def infTreeChild (u : InfTreeInternal d) (j : Fin d) : InfTreeNonRoot d :=
  ⟨u.1, @Fin.snoc u.1 (fun _ ↦ Fin d) u.2 j⟩
theorem infTreeChild_def (u : InfTreeInternal d) (j : Fin d) :
    infTreeChild u j = ⟨u.1, @Fin.snoc u.1 (fun _ ↦ Fin d) u.2 j⟩ := by rfl

/-- Ancestor in `InfTreeNonRoot d` at step `i : Fin v.1` along the path to `v : InfTreeNode d`. -/
def infTreePrefixNonRoot (v : InfTreeNode d) (i : Fin v.1) : InfTreeNonRoot d :=
  ⟨i.1, fun k ↦ v.2 ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩
theorem infTreePrefixNonRoot_def (v : InfTreeNode d) (i : Fin v.1) : infTreePrefixNonRoot v i =
    ⟨i.1, fun k ↦ v.2 ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩ := by rfl

/-- Location trace along the path from the root to `v : InfTreeNode d`. -/
def infTreeTrace (θ : InfTreeNonRoot d → X × ℝ) (v : InfTreeNode d) : Fin v.1 → X :=
  fun i ↦ (θ (infTreePrefixNonRoot v i)).1
theorem infTreeTrace_def (θ : InfTreeNonRoot d → X × ℝ) (v : InfTreeNode d) :
    infTreeTrace θ v = fun i ↦ (θ (infTreePrefixNonRoot v i)).1 := by rfl
@[simp] theorem infTreeTrace_apply (θ : InfTreeNonRoot d → X × ℝ) (v : InfTreeNode d)
    (i : Fin v.1) : infTreeTrace θ v i = (θ (infTreePrefixNonRoot v i)).1 := by rfl

/-- Restrict an infinite tree parameterization `θ : InfTreeNonRoot d → X × ℝ` to depth `T`. -/
def infTreeRestrict (T : ℕ) (θ : InfTreeNonRoot d → X × ℝ) : FinTreeNonRoot d T → X × ℝ :=
  fun v ↦ θ ⟨v.1.1, v.2⟩
theorem infTreeRestrict_def (T : ℕ) (θ : InfTreeNonRoot d → X × ℝ) :
    infTreeRestrict T θ = fun v ↦ θ ⟨v.1.1, v.2⟩ := by rfl
@[simp] theorem infTreeRestrict_apply (T : ℕ) (θ : InfTreeNonRoot d → X × ℝ)
    (v : FinTreeNonRoot d T) : infTreeRestrict T θ v = θ ⟨v.1.1, v.2⟩ := by rfl

variable [MeasurableSpace X]

/-- Infinite-horizon parameter set `Θ_∞ ⊆ (X × ℝ)^{𝒱_∞}` of valid `d`-ary tree laws. -/
def InfTreeParam (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    Set (InfTreeNonRoot (coarseDim Phi S) → X × ℝ) :=
  {θ | (∀ v, (θ v).1 ∈ effDomain Phi S) ∧ (∀ v, (θ v).2 ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ u : InfTreeInternal (coarseDim Phi S),
      ∑ j, (θ (infTreeChild u j)).2 = 1 ∧
      ∑ j, (θ (infTreeChild u j)).2 • Phi (θ (infTreeChild u j)).1 ∈ S ∧
      Function.Injective fun j ↦ (θ (infTreeChild u j)).1)}

theorem InfTreeParam_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    InfTreeParam Phi S = {θ | (∀ v, (θ v).1 ∈ effDomain Phi S) ∧
      (∀ v, (θ v).2 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u : InfTreeInternal (coarseDim Phi S),
        ∑ j, (θ (infTreeChild u j)).2 = 1 ∧
        ∑ j, (θ (infTreeChild u j)).2 • Phi (θ (infTreeChild u j)).1 ∈ S ∧
        Function.Injective fun j ↦ (θ (infTreeChild u j)).1)} := by rfl

@[simp] theorem mem_InfTreeParam_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} :
    θ ∈ InfTreeParam Phi S ↔ (∀ v, (θ v).1 ∈ effDomain Phi S) ∧
      (∀ v, (θ v).2 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u : InfTreeInternal (coarseDim Phi S),
        ∑ j, (θ (infTreeChild u j)).2 = 1 ∧
        ∑ j, (θ (infTreeChild u j)).2 • Phi (θ (infTreeChild u j)).1 ∈ S ∧
        Function.Injective fun j ↦ (θ (infTreeChild u j)).1) := by exact Iff.rfl

theorem infTreeRestrict_mem_finTreeParamSet (T : ℕ) {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} (hθ : θ ∈ InfTreeParam Phi S) :
    infTreeRestrict T θ ∈ finTreeParamSet Phi S T := by
  obtain ⟨h1, h2, h3⟩ := mem_InfTreeParam_iff.mp hθ
  exact mem_finTreeParamSet_iff.mpr
    ⟨fun v ↦ h1 ⟨v.1.1, v.2⟩, fun v ↦ h2 ⟨v.1.1, v.2⟩, fun u ↦ h3 ⟨u.1.1, u.2⟩⟩

private lemma infTreeTrace_injective {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} (hθ : θ ∈ InfTreeParam Phi S)
    (s : ℕ) {p₁ p₂ : Fin s → Fin (coarseDim Phi S)}
    (heq : infTreeTrace θ ⟨s, p₁⟩ = infTreeTrace θ ⟨s, p₂⟩) : p₁ = p₂ :=
  finTreeTrace_injective_of_depth (infTreeRestrict_mem_finTreeParamSet s hθ) (Nat.lt_succ_self s)
    (by
      ext i
      have hi := congrFun heq i
      dsimp only [infTreeTrace, infTreePrefixNonRoot] at hi
      simpa [finTreeTrace_apply, finTreePrefixNonRoot_def, infTreeRestrict_apply] using hi)

private noncomputable def infTreeRootLaw (θ : InfTreeNonRoot d → X × ℝ) : Measure X :=
  ∑ j : Fin d, ENNReal.ofReal (θ (infTreeChild ⟨0, Fin.elim0⟩ j)).2 •
    Measure.dirac (θ (infTreeChild ⟨0, Fin.elim0⟩ j)).1

private noncomputable def infTreeStepLaw (θ : InfTreeNonRoot d → X × ℝ) (n : ℕ)
    (u : Fin (n + 1) → Fin d) : Measure X :=
  ∑ j : Fin d, ENNReal.ofReal (θ (infTreeChild ⟨n + 1, u⟩ j)).2 •
    Measure.dirac (θ (infTreeChild ⟨n + 1, u⟩ j)).1

private lemma isProbabilityMeasure_infTreeRootLaw {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} (hθ : θ ∈ InfTreeParam Phi S) :
    IsProbabilityMeasure (infTreeRootLaw θ) :=
  isProbabilityMeasure_sum_dirac Finset.univ _ (fun _ _ ↦ ((mem_InfTreeParam_iff.mp hθ).2.1 _).1)
    ((mem_InfTreeParam_iff.mp hθ).2.2 ⟨0, Fin.elim0⟩).1 _

private lemma isProbabilityMeasure_infTreeStepLaw {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} (hθ : θ ∈ InfTreeParam Phi S)
    (n : ℕ) (u : Fin (n + 1) → Fin (coarseDim Phi S)) :
    IsProbabilityMeasure (infTreeStepLaw θ n u) :=
  isProbabilityMeasure_sum_dirac Finset.univ _ (fun _ _ ↦ ((mem_InfTreeParam_iff.mp hθ).2.1 _).1)
    ((mem_InfTreeParam_iff.mp hθ).2.2 ⟨n + 1, u⟩).1 _

private def iicToFin (n : ℕ) (x : Π _ : Finset.Iic n, X) : Fin (n + 1) → X :=
  fun i ↦ x ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩

private def finToIic (n : ℕ) (x : Fin (n + 1) → X) : Π _ : Finset.Iic n, X :=
  fun i ↦ x ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩

private lemma measurable_iicToFin (n : ℕ) : Measurable (iicToFin (X := X) n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma measurable_finToIic (n : ℕ) : Measurable (finToIic (X := X) n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private noncomputable def infTreeStepFun (θ : InfTreeNonRoot d → X × ℝ) (n : ℕ)
    (x : Π _ : Finset.Iic n, X) : Measure X :=
  let _ := Classical.propDecidable
  if h : ∃ u : Fin (n + 1) → Fin d, iicToFin n x = infTreeTrace θ ⟨n + 1, u⟩ then
    infTreeStepLaw θ n h.choose
  else infTreeRootLaw θ

private lemma infTreeStepFun_eq_of_eq (θ : InfTreeNonRoot d → X × ℝ) {n : ℕ}
    (hinj : ∀ {p₁ p₂ : Fin (n + 1) → Fin d},
      infTreeTrace θ ⟨n + 1, p₁⟩ = infTreeTrace θ ⟨n + 1, p₂⟩ → p₁ = p₂)
    {x : Π _ : Finset.Iic n, X} {u₀ : Fin (n + 1) → Fin d}
    (hu₀ : iicToFin n x = infTreeTrace θ ⟨n + 1, u₀⟩) :
    infTreeStepFun θ n x = infTreeStepLaw θ n u₀ := by
  classical
  have hex : ∃ u, iicToFin n x = infTreeTrace θ ⟨n + 1, u⟩ := ⟨u₀, hu₀⟩
  simp only [infTreeStepFun, hex, ↓reduceDIte]
  exact congrArg (infTreeStepLaw θ n) (hinj (hex.choose_spec.symm.trans hu₀))

private lemma infTreeStepFun_apply_eq (θ : InfTreeNonRoot d → X × ℝ) (n : ℕ)
    (hinj : ∀ {p₁ p₂ : Fin (n + 1) → Fin d},
      infTreeTrace θ ⟨n + 1, p₁⟩ = infTreeTrace θ ⟨n + 1, p₂⟩ → p₁ = p₂)
    (s : Set X) (x : Π _ : Finset.Iic n, X) :
    infTreeStepFun θ n x s =
      (∑ u : Fin (n + 1) → Fin d, (iicToFin n ⁻¹' {infTreeTrace θ ⟨n + 1, u⟩}).indicator
          (fun _ ↦ infTreeStepLaw θ n u s) x) +
        (iicToFin n ⁻¹' (Set.range fun u : Fin (n + 1) → Fin d ↦
          infTreeTrace θ ⟨n + 1, u⟩)ᶜ).indicator (fun _ ↦ infTreeRootLaw θ s) x := by
  classical
  by_cases hx : ∃ u, iicToFin n x = infTreeTrace θ ⟨n + 1, u⟩
  · obtain ⟨u₀, hu₀⟩ := hx
    rw [infTreeStepFun_eq_of_eq θ hinj hu₀, Set.indicator_of_notMem (not_not.mpr ⟨u₀, hu₀.symm⟩),
      add_zero, Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
    · rw [Set.indicator_of_mem (by simpa using hu₀)]
    · exact fun u _ hne ↦ Set.indicator_of_notMem
        (fun (h : iicToFin n x = infTreeTrace θ ⟨n + 1, u⟩) ↦ hne (hinj (h.symm.trans hu₀))) _
  · simp only [infTreeStepFun, hx, ↓reduceDIte]
    rw [Set.indicator_of_mem (by rintro ⟨u, hu⟩; exact hx ⟨u, hu.symm⟩),
      Finset.sum_eq_zero (fun u _ ↦ Set.indicator_of_notMem (fun h ↦ hx ⟨u, h⟩) _), zero_add]

private noncomputable def infTreeStepKernel [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} (hθ : θ ∈ InfTreeParam Phi S) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, X) X where
  toFun := infTreeStepFun θ n
  measurable' := Measure.measurable_of_measurable_coe _ fun s _ ↦ by
    rw [show (fun x ↦ infTreeStepFun θ n x s) = _ from
      funext (infTreeStepFun_apply_eq θ n (infTreeTrace_injective hθ (n + 1)) s)]
    exact (Finset.measurable_sum _ fun u _ ↦ measurable_const.indicator
      ((measurableSet_singleton _).preimage (measurable_iicToFin n))).add
      (measurable_const.indicator
        (((Set.finite_range _).measurableSet.compl).preimage (measurable_iicToFin n)))

private lemma isMarkovKernel_infTreeStepKernel [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ} (hθ : θ ∈ InfTreeParam Phi S) (n : ℕ) :
    IsMarkovKernel (infTreeStepKernel hθ n) := ⟨fun x ↦ by
  classical
  by_cases hx : ∃ u, iicToFin n x = infTreeTrace θ ⟨n + 1, u⟩
  · obtain ⟨u, hu⟩ := hx
    change IsProbabilityMeasure (infTreeStepFun θ n x)
    rw [infTreeStepFun_eq_of_eq θ (infTreeTrace_injective hθ (n + 1)) hu]
    exact isProbabilityMeasure_infTreeStepLaw hθ n u
  · change IsProbabilityMeasure (infTreeStepFun θ n x)
    simp only [infTreeStepFun, hx, ↓reduceDIte]; exact isProbabilityMeasure_infTreeRootLaw hθ⟩

/-- Induced infinite-horizon probability measure `Q_θ` on `ℕ → X` constructed via Ionescu–Tulcea
`ProbabilityTheory.Kernel.trajMeasure`. -/
noncomputable def seqCoarseMeasure [MeasurableSingletonClass X]
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ : θ ∈ InfTreeParam Phi S) :
    Measure (ℕ → X) :=
  let _ := isProbabilityMeasure_infTreeRootLaw hθ
  let _ := fun n ↦ isMarkovKernel_infTreeStepKernel hθ n
  Kernel.trajMeasure (X := fun _ : ℕ ↦ X) (infTreeRootLaw θ) (infTreeStepKernel hθ)

theorem isProbabilityMeasure_seqCoarseMeasure [MeasurableSingletonClass X]
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ : θ ∈ InfTreeParam Phi S) :
    IsProbabilityMeasure (seqCoarseMeasure Phi S θ hθ) := by
  dsimp only [seqCoarseMeasure]
  let _ := isProbabilityMeasure_infTreeRootLaw hθ
  let _ := fun n ↦ isMarkovKernel_infTreeStepKernel hθ n
  infer_instance

/-- Coarsened infinite-horizon hypothesis `bar ℋ_{Φ, S}^∞`. -/
def seqCoarseHyp [MeasurableSingletonClass X] (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    Set (Measure (ℕ → X)) :=
  {Q | ∃ (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ : θ ∈ InfTreeParam Phi S),
    Q = seqCoarseMeasure Phi S θ hθ}

theorem seqCoarseHyp_def [MeasurableSingletonClass X] (Phi : X → Fin m → ℝ)
    (S : Set (Fin m → ℝ)) :
    seqCoarseHyp Phi S = {Q | ∃ (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ)
      (hθ : θ ∈ InfTreeParam Phi S), Q = seqCoarseMeasure Phi S θ hθ} := by rfl

@[simp] theorem mem_seqCoarseHyp_iff [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {Q : Measure (ℕ → X)} :
    Q ∈ seqCoarseHyp Phi S ↔ ∃ (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ)
      (hθ : θ ∈ InfTreeParam Phi S), Q = seqCoarseMeasure Phi S θ hθ := by exact Iff.rfl

private def finSnocEquiv {α : Type*} (n : ℕ) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun p := @Fin.snoc n (fun _ ↦ α) p.1 p.2
  invFun v := (Fin.init v, v (Fin.last n))
  left_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv v := Fin.snoc_init_self v

private lemma seqCoarseMeasure_map_seqPrefix_succ [MeasurableSingletonClass X]
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ : θ ∈ InfTreeParam Phi S) :
    ∀ t : ℕ, (seqCoarseMeasure Phi S θ hθ).map (seqPrefix (t + 1)) =
      finTreeMeasure Phi S (t + 1) (infTreeRestrict (t + 1) θ)
  | 0 => by
    let _ := isProbabilityMeasure_infTreeRootLaw hθ
    let _ := fun n ↦ isMarkovKernel_infTreeStepKernel hθ n
    have hfrestrict : (seqCoarseMeasure Phi S θ hθ).map (Preorder.frestrictLe 0) =
        (infTreeRootLaw θ).map (MeasurableEquiv.piUnique _).symm := by
      rw [seqCoarseMeasure, Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have hmc : Measurable (fun x : X ↦ (fun _ : Fin (0 + 1) ↦ x)) :=
      Measurable.of_eval fun _ ↦ measurable_id
    rw [show seqPrefix (X := X) (0 + 1) = iicToFin 0 ∘ Preorder.frestrictLe 0 from
        by ext ω i; simp [seqPrefix_apply, iicToFin],
      ← Measure.map_map (measurable_iicToFin 0) (Preorder.measurable_frestrictLe 0), hfrestrict,
      Measure.map_map (measurable_iicToFin 0) (MeasurableEquiv.piUnique _).symm.measurable,
      show (iicToFin (X := X) 0) ∘ (MeasurableEquiv.piUnique _).symm = fun x _ ↦ x from
        by ext x i; simp [iicToFin],
      infTreeRootLaw, map_sum_dirac Finset.univ _ _ hmc, finTreeMeasure_def]
    let e : Fin (coarseDim Phi S) ≃ (Fin 1 → Fin (coarseDim Phi S)) :=
      ⟨fun j _ ↦ j, fun v ↦ v 0, fun _ ↦ rfl, fun v ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    have hsn : (fun _ : Fin 1 ↦ j) = @Fin.snoc 0 (fun _ ↦ Fin (coarseDim Phi S)) Fin.elim0 j :=
      funext fun k ↦ by rw [Fin.eq_zero k]; simp [Fin.snoc]
    have hprob : finTreePathProb (infTreeRestrict 1 θ) (finTreeLeafNode (fun _ : Fin 1 ↦ j)) =
        (θ (infTreeChild ⟨0, Fin.elim0⟩ j)).2 := by
      change finTreePathProb (infTreeRestrict 1 θ) ⟨⟨1, Nat.lt_succ_self _⟩, fun _ ↦ j⟩ = _
      rw [finTreePathProb_def]
      refine (Fin.prod_univ_one _).trans ?_
      rw [finTreePrefixNonRoot_def, infTreeRestrict_apply, infTreeChild_def]
      exact congrArg (fun v ↦ (θ v).2) (Sigma.ext rfl (heq_of_eq hsn))
    have htrace : finTreeLeafTrace (infTreeRestrict 1 θ) (fun _ : Fin 1 ↦ j) =
        fun _ : Fin 1 ↦ (θ (infTreeChild ⟨0, Fin.elim0⟩ j)).1 := by
      ext i; rw [Fin.eq_zero i]
      simp only [finTreeLeafTrace_apply, infTreeRestrict_apply, infTreeChild_def]
      exact congrArg (fun v ↦ (θ v).1) (Sigma.ext rfl (heq_of_eq hsn))
    change _ = ENNReal.ofReal (finTreePathProb (infTreeRestrict 1 θ)
        (finTreeLeafNode (fun _ : Fin 1 ↦ j))) •
      Measure.dirac (finTreeLeafTrace (infTreeRestrict 1 θ) (fun _ : Fin 1 ↦ j))
    rw [hprob, htrace]
  | t + 1 => by
    let _ := isProbabilityMeasure_infTreeRootLaw hθ
    let _ := fun n ↦ isMarkovKernel_infTreeStepKernel hθ n
    have hQ_eq : (seqCoarseMeasure Phi S θ hθ).map (Preorder.frestrictLe t) =
        (finTreeMeasure Phi S (t + 1) (infTreeRestrict (t + 1) θ)).map (finToIic t) := by
      rw [← seqCoarseMeasure_map_seqPrefix_succ Phi S θ hθ t,
        show seqPrefix (X := X) (t + 1) = iicToFin t ∘ Preorder.frestrictLe t from
          by ext ω i; simp [seqPrefix_apply, iicToFin],
        ← Measure.map_map (measurable_iicToFin t) (Preorder.measurable_frestrictLe t),
        Measure.map_map (measurable_finToIic t) (measurable_iicToFin t),
        show finToIic (X := X) t ∘ iicToFin t = id from by ext z i; simp [finToIic, iicToFin],
        Measure.map_id]
    let ψ : (Π _ : Finset.Iic t, X) × X → (Fin (t + 2) → X) :=
      fun p ↦ @Fin.snoc (t + 1) (fun _ ↦ X) (iicToFin t p.1) p.2
    have hψ_meas : Measurable ψ := Measurable.of_eval fun i ↦ Fin.lastCases
      (by simp only [ψ, Fin.snoc_last]; exact measurable_snd)
      (fun j ↦ by
        simp only [ψ, Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp ((measurable_iicToFin t).comp measurable_fst)) i
    have hcomp : seqPrefix (X := X) (t + 2) =
        ψ ∘ (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) :=
      funext fun ω ↦ funext (Fin.lastCases (by simp [ψ, seqPrefix_apply])
        (fun j ↦ by simp [ψ, Fin.snoc_castSucc, seqPrefix_apply, iicToFin]))
    have hmap_cp : (seqCoarseMeasure Phi S θ hθ).map
        (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) =
        (seqCoarseMeasure Phi S θ hθ).map (Preorder.frestrictLe t) ⊗ₘ infTreeStepKernel hθ t :=
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm
    rw [hcomp, ← Measure.map_map hψ_meas ((Preorder.measurable_frestrictLe t).prodMk
      (measurable_pi_apply (t + 1))), hmap_cp, hQ_eq, finTreeMeasure_def,
      map_sum_dirac Finset.univ _ _ (measurable_finToIic t),
      sum_dirac_compProd_map _ _ _ _ hψ_meas]
    have hterm (u : Fin (t + 1) → Fin (coarseDim Phi S)) :
        ENNReal.ofReal (finTreePathProb (infTreeRestrict (t + 1) θ) (finTreeLeafNode u)) •
          ((infTreeStepKernel hθ t)
            (finToIic t (finTreeLeafTrace (infTreeRestrict (t + 1) θ) u))).map
            (fun z ↦ ψ (finToIic t (finTreeLeafTrace (infTreeRestrict (t + 1) θ) u), z)) =
          ∑ j : Fin (coarseDim Phi S),
            ENNReal.ofReal (finTreePathProb (infTreeRestrict (t + 2) θ)
              (finTreeLeafNode (@Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j))) •
              Measure.dirac (finTreeLeafTrace (infTreeRestrict (t + 2) θ)
                (@Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j)) := by
      have htr : finTreeLeafTrace (infTreeRestrict (t + 1) θ) u = infTreeTrace θ ⟨t + 1, u⟩ := by
        ext i
        simp [finTreeLeafTrace_apply, infTreeTrace_apply, infTreePrefixNonRoot_def,
          infTreeRestrict_apply]
      rw [htr, show infTreeStepKernel hθ t (finToIic t (infTreeTrace θ ⟨t + 1, u⟩)) =
          infTreeStepLaw θ t u from infTreeStepFun_eq_of_eq θ (infTreeTrace_injective hθ (t + 1))
            (by ext i; rfl),
        infTreeStepLaw, show (fun z ↦ ψ (finToIic t (infTreeTrace θ ⟨t + 1, u⟩), z)) =
          ψ ∘ Prod.mk (finToIic t (infTreeTrace θ ⟨t + 1, u⟩)) from rfl,
        map_sum_dirac Finset.univ _ _ (hψ_meas.comp measurable_prodMk_left), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsnoc_tr : (ψ ∘ Prod.mk (finToIic t (infTreeTrace θ ⟨t + 1, u⟩)))
          (θ (infTreeChild ⟨t + 1, u⟩ j)).1 = finTreeLeafTrace (infTreeRestrict (t + 2) θ)
            (@Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j) := by
        ext i; refine Fin.lastCases (by simp [ψ, infTreeChild_def, Fin.snoc_last]) (fun k ↦ by
          simp only [Function.comp_apply, ψ, Fin.snoc_castSucc, iicToFin, infTreeTrace_def,
            infTreePrefixNonRoot_def, finTreeLeafTrace_apply, infTreeRestrict_apply]
          refine congrArg (fun v ↦ (θ v).1) (Sigma.ext rfl (heq_of_eq (funext fun l ↦ ?_)))
          change u ⟨l.1, _⟩ = (@Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j)
            (⟨l.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp l.isLt) k.isLt⟩ : Fin (t + 1)).castSucc
          rw [Fin.snoc_castSucc]) i
      have hsnoc_pr : finTreePathProb (infTreeRestrict (t + 2) θ)
            (finTreeLeafNode (@Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j)) =
          finTreePathProb (infTreeRestrict (t + 1) θ) (finTreeLeafNode u) *
            (θ (infTreeChild ⟨t + 1, u⟩ j)).2 := by
        change finTreePathProb (infTreeRestrict (t + 2) θ)
            ⟨⟨t + 2, Nat.lt_succ_self _⟩,
              @Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j⟩ = _
        rw [finTreePathProb_succ, Fin.init_snoc, Fin.snoc_last, finTreeChild_def,
          infTreeRestrict_apply, infTreeChild_def]
        congr 1
        simp only [finTreePathProb_def, finTreeLeafNode_def, finTreePrefixNonRoot_def,
          infTreeRestrict_apply, Fin.val_last]
      rw [smul_smul, hsnoc_pr, ENNReal.ofReal_mul (finTreePathProb_nonneg
        (infTreeRestrict_mem_finTreeParamSet (t + 1) hθ) _), hsnoc_tr]
    simp_rw [hterm]
    rw [← Fintype.sum_prod_type' (fun u j ↦ ENNReal.ofReal (finTreePathProb
      (infTreeRestrict (t + 2) θ) (finTreeLeafNode (@Fin.snoc (t + 1)
        (fun _ ↦ Fin (coarseDim Phi S)) u j))) • Measure.dirac (finTreeLeafTrace
      (infTreeRestrict (t + 2) θ) (@Fin.snoc (t + 1) (fun _ ↦ Fin (coarseDim Phi S)) u j))),
      finTreeMeasure_def]
    exact Fintype.sum_equiv (finSnocEquiv (t + 1)) _ _ (fun _ ↦ rfl)

theorem seqCoarseMeasure_map_seqPrefix [MeasurableSingletonClass X]
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ : θ ∈ InfTreeParam Phi S) :
    ∀ T : ℕ, (seqCoarseMeasure Phi S θ hθ).map (seqPrefix T) =
      finTreeMeasure Phi S T (infTreeRestrict T θ)
  | 0 => by
    have := isProbabilityMeasure_seqCoarseMeasure Phi S θ hθ
    have := isProbabilityMeasure_finTreeMeasure (infTreeRestrict_mem_finTreeParamSet 0 hθ)
    have : IsProbabilityMeasure ((seqCoarseMeasure Phi S θ hθ).map (seqPrefix 0)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_seqPrefix 0).aemeasurable).mpr
        inferInstance
    exact measure_eq_of_subsingleton _ _
  | t + 1 => seqCoarseMeasure_map_seqPrefix_succ Phi S θ hθ t

end InfiniteTrees

/-! ### Coarsened Hypothesis Inclusions (`lemma:coarse`) and Borelianity (`lemma:ThBor`) -/

section CoarseAndBorel

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private noncomputable def finTreeCondExpFun {d T : ℕ}
    (Phi : X → Fin m → ℝ) (θ : FinTreeNonRoot d T → X × ℝ) (t : Fin T)
    (z : Fin (min t.1 T) → X) : Fin m → ℝ :=
  ∑ u : Fin t.1 → Fin d, by
    classical
    exact if (fun i : Fin t.1 ↦ z ⟨i.1, lt_of_lt_of_le i.isLt (le_min le_rfl t.isLt.le)⟩) =
        finTreeTrace θ ⟨⟨t.1, Nat.lt_succ_of_lt t.isLt⟩, u⟩ then
      ∑ j : Fin d, (θ (finTreeChild ⟨t, u⟩ j)).2 • Phi (θ (finTreeChild ⟨t, u⟩ j)).1
    else 0

private lemma measurable_finTreeCondExpFun [MeasurableSingletonClass X] {d T : ℕ}
    (Phi : X → Fin m → ℝ) (θ : FinTreeNonRoot d T → X × ℝ) (t : Fin T) :
    Measurable (finTreeCondExpFun Phi θ t) := by
  classical
  refine Finset.measurable_sum _ fun u _ ↦ Measurable.ite ((measurableSet_singleton _).preimage
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)) measurable_const measurable_const

private lemma finTreeCondExpFun_leaf {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T)
    (t : Fin T) (v : Fin T → Fin (coarseDim Phi S)) :
    finTreeCondExpFun Phi θ t (finPrefix T t.1 (finTreeLeafTrace θ v)) =
      ∑ j : Fin (coarseDim Phi S),
        (θ (finTreeChild ⟨t, finTake t.isLt.le v⟩ j)).2 •
          Phi (θ (finTreeChild ⟨t, finTake t.isLt.le v⟩ j)).1 := by
  classical
  let u₀ := finTake t.isLt.le v
  have htr : (fun i : Fin t.1 ↦ finPrefix T t.1 (finTreeLeafTrace θ v)
      ⟨i.1, lt_of_lt_of_le i.isLt (le_min le_rfl t.isLt.le)⟩) =
      finTreeTrace θ ⟨⟨t.1, Nat.lt_succ_of_lt t.isLt⟩, u₀⟩ := by
    ext i
    simp only [finPrefix_apply, finTreeLeafTrace_apply, finTreeTrace_apply,
      finTreePrefixNonRoot_def, u₀, finTake_apply]
  dsimp only [finTreeCondExpFun]
  rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd htr h
  · exact fun u _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (finTreeTrace_injective_of_depth hθ (Nat.lt_succ_of_lt t.isLt) (htr.symm.trans h))
        hne.symm

private lemma finTreeCondExpFun_condExp [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T)
    (t : Fin T) :
    (finTreeMeasure Phi S T θ)[fun y ↦ Phi (y t) | finFiltration X T t.1] =ᵐ[
      finTreeMeasure Phi S T θ]
      fun x ↦ finTreeCondExpFun Phi θ t (finPrefix T t.1 x) := by
  classical
  have := isProbabilityMeasure_finTreeMeasure hθ
  let g : (Fin T → X) → Fin m → ℝ := fun x ↦ finTreeCondExpFun Phi θ t (finPrefix T t.1 x)
  have hg_strong : StronglyMeasurable[finFiltration X T t.1] g := by
    rw [finFiltration_apply]
    exact (measurable_finTreeCondExpFun Phi θ t).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hPhi_t : Measurable (fun x : Fin T → X ↦ Phi (x t)) := hPhi.comp (measurable_pi_apply t)
  have hg_meas : Measurable g :=
    (measurable_finTreeCondExpFun Phi θ t).comp (measurable_finPrefix T t.1)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((finFiltration X T).le t.1)
    (integrable_finTreeMeasure θ hPhi_t)
    (fun _ _ _ ↦ (integrable_finTreeMeasure θ hg_meas).integrableOn)
    ?_ hg_strong.aestronglyMeasurable).symm
  rintro B hB -; rw [finFiltration_apply] at hB; obtain ⟨C, hC_meas, rfl⟩ := hB
  have hB_meas : MeasurableSet (finPrefix T t.1 ⁻¹' C) :=
    hC_meas.preimage (measurable_finPrefix T t.1)
  rw [finTreeMeasure_def,
    setIntegral_sum_dirac hg_meas hB_meas _ _ (fun _ _ ↦ finTreePathProb_nonneg hθ _),
    setIntegral_sum_dirac hPhi_t hB_meas _ _ (fun _ _ ↦ finTreePathProb_nonneg hθ _)]
  have split_proj (F : (Fin T → Fin (coarseDim Phi S)) → Fin m → ℝ) :
      (∑ v, F v) = ∑ u, ∑ v, if finTake t.isLt.le v = u then F v else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by simp
  rw [split_proj, split_proj]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  let z_u : Fin (min t.1 T) → X := fun i ↦ finTreeTrace θ ⟨⟨t.1, Nat.lt_succ_of_lt t.isLt⟩, u⟩
    ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩
  have hpref_u (v : Fin T → Fin (coarseDim Phi S)) (hv : finTake t.isLt.le v = u) :
      finPrefix T t.1 (finTreeLeafTrace θ v) = z_u := by
    ext i; simp only [finPrefix_apply, finTreeLeafTrace_apply, z_u, finTreeTrace_apply,
      finTreePrefixNonRoot_def]
    exact congrArg (fun w ↦ (θ w).1) (Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun l ↦ by
      simpa [finTake_apply] using congrFun hv ⟨l.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp l.isLt)
        (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))⟩)))
  by_cases hz_u : z_u ∈ C
  · have htermL (v : Fin T → Fin (coarseDim Phi S)) :
        (if finTake t.isLt.le v = u then (finPrefix T t.1 ⁻¹' C).indicator
            (fun y ↦ finTreePathProb θ (finTreeLeafNode v) • g y)
              (finTreeLeafTrace θ v) else 0) =
          (if finTake t.isLt.le v = u then finTreePathProb θ (finTreeLeafNode v) else 0) •
            ∑ j : Fin (coarseDim Phi S),
              (θ (finTreeChild ⟨t, u⟩ j)).2 • Phi (θ (finTreeChild ⟨t, u⟩ j)).1 := by
      by_cases hv : finTake t.isLt.le v = u <;>
        simp [hv, Set.indicator, hpref_u, hz_u, g, finTreeCondExpFun_leaf hθ t v]
    have hsplit_j (v : Fin T → Fin (coarseDim Phi S)) :
        (if finTake t.isLt.le v = u then (finPrefix T t.1 ⁻¹' C).indicator
            (fun y ↦ finTreePathProb θ (finTreeLeafNode v) • Phi (y t))
              (finTreeLeafTrace θ v) else 0) =
          ∑ j : Fin (coarseDim Phi S),
            if finTake t.isLt v = @Fin.snoc t.1 (fun _ ↦ Fin (coarseDim Phi S)) u j then
              finTreePathProb θ (finTreeLeafNode v) • Phi (θ (finTreeChild ⟨t, u⟩ j)).1
            else 0 := by
      by_cases hv : finTake t.isLt.le v = u
      · have harg : (⟨t, fun k ↦ v ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) t.isLt⟩⟩ :
            FinTreeNonRoot (coarseDim Phi S) T) = finTreeChild ⟨t, u⟩ (v t) := by
          rw [finTreeChild_def]
          refine Sigma.ext rfl (heq_of_eq (funext (Fin.lastCases ?_ fun l ↦ ?_)))
          · dsimp only; rw [Fin.snoc_last]; rfl
          · dsimp only; rw [Fin.snoc_castSucc]; simpa [finTake_apply] using congrFun hv l
        simp only [hv, Set.indicator, Set.mem_preimage, hpref_u v hv, hz_u, ↓reduceIte,
          finTake_snoc_iff t.isLt v u, true_and]
        rw [Finset.sum_eq_single_of_mem (v t) (Finset.mem_univ _)]
        · have hvt : v ⟨t.1, t.isLt⟩ = v t := rfl
          simp only [hvt, ↓reduceIte, finTreeLeafTrace_apply, harg]
        · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm
      · simp only [hv, ↓reduceIte, finTake_snoc_iff t.isLt v u, false_and, Finset.sum_const_zero]
    have hj_sum (j : Fin (coarseDim Phi S)) :
        (∑ v, if finTake t.isLt v = @Fin.snoc t.1 (fun _ ↦ Fin (coarseDim Phi S)) u j then
          finTreePathProb θ (finTreeLeafNode v) • Phi (θ (finTreeChild ⟨t, u⟩ j)).1 else 0) =
        (finTreePathProb θ ⟨⟨t.1, Nat.lt_succ_of_lt t.isLt⟩, u⟩ *
          (θ (finTreeChild ⟨t, u⟩ j)).2) • Phi (θ (finTreeChild ⟨t, u⟩ j)).1 := by
      have hsn := sum_finTreeLeaf_prefix hθ (T - (t.1 + 1)) (t.1 + 1) t.isLt rfl
        (@Fin.snoc t.1 (fun _ ↦ Fin (coarseDim Phi S)) u j)
      rw [finTreePathProb_succ, Fin.init_snoc, Fin.snoc_last] at hsn
      have hfac : ∀ v : Fin T → Fin (coarseDim Phi S),
          (if finTake t.isLt v = @Fin.snoc t.1 (fun _ ↦ Fin (coarseDim Phi S)) u j then
            finTreePathProb θ (finTreeLeafNode v) • Phi (θ (finTreeChild ⟨t, u⟩ j)).1 else 0) =
          (if finTake t.isLt v = @Fin.snoc t.1 (fun _ ↦ Fin (coarseDim Phi S)) u j then
            finTreePathProb θ (finTreeLeafNode v) else 0) • Phi (θ (finTreeChild ⟨t, u⟩ j)).1 :=
        fun v ↦ by by_cases h : finTake t.isLt v =
            @Fin.snoc t.1 (fun _ ↦ Fin (coarseDim Phi S)) u j <;> simp [h]
      simp_rw [hfac, ← Finset.sum_smul, hsn]
    simp_rw [htermL, ← Finset.sum_smul, sum_finTreeLeaf_prefix hθ (T - t.1) t.1 t.isLt.le rfl u,
      hsplit_j]
    rw [Finset.sum_comm]; simp_rw [hj_sum, ← smul_smul, ← Finset.smul_sum]
  · have hzero (F : (Fin T → X) → Fin m → ℝ) :
        (∑ v, if finTake t.isLt.le v = u then (finPrefix T t.1 ⁻¹' C).indicator
          (fun y ↦ finTreePathProb θ (finTreeLeafNode v) • F y) (finTreeLeafTrace θ v) else 0) =
          0 := Finset.sum_eq_zero fun v _ ↦ by
      by_cases hv : finTake t.isLt.le v = u <;> simp [hv, Set.indicator, hpref_u, hz_u]
    rw [hzero g, hzero (fun x ↦ Phi (x t))]

theorem finTreeMeasure_mem_finCondHyp [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T) :
    finTreeMeasure Phi S T θ ∈ finCondHyp Phi S T := by
  let Q := finTreeMeasure Phi S T θ
  have := isProbabilityMeasure_finTreeMeasure hθ
  refine mem_finCondHyp_iff.mpr ⟨inferInstance, fun t ↦ ⟨?_, ?_⟩⟩
  · exact integrable_finTreeMeasure θ (hPhi.comp (measurable_pi_apply t))
  · have hae_supp : ∀ᵐ x ∂Q, ∃ v : Fin T → Fin (coarseDim Phi S), x = finTreeLeafTrace θ v := by
      have hQ_compl : Q (Set.range (finTreeLeafTrace θ))ᶜ = 0 := by
        change (finTreeMeasure Phi S T θ) _ = 0
        rw [finTreeMeasure_def, sum_measure_apply]
        exact Finset.sum_eq_zero fun v _ ↦ by
          rw [Measure.dirac_apply' _ (Set.finite_range _).measurableSet.compl,
            Set.indicator_of_notMem (not_not.mpr ⟨v, rfl⟩), mul_zero]
      exact (ae_iff.mpr hQ_compl).mono fun x ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩
    filter_upwards [finTreeCondExpFun_condExp hPhi hθ t, hae_supp] with x hx_eq ⟨v, hv⟩
    rw [hx_eq, hv, finTreeCondExpFun_leaf hθ t v]
    exact ((mem_finTreeParamSet_iff.mp hθ).2.2 ⟨t, finTake t.isLt.le v⟩).2.1

/-- Inclusion of finite-horizon coarsened hypotheses (`lemma:coarse`, finite case). -/
theorem finCoarseHyp_subset_finCondHyp [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) (S : Set (Fin m → ℝ)) (T : ℕ) :
    finCoarseHyp Phi S T ⊆ finCondHyp Phi S T := by
  rintro Q hQ; obtain ⟨θ, hθ, rfl⟩ := mem_finCoarseHyp_iff.mp hQ
  exact finTreeMeasure_mem_finCondHyp hPhi hθ

theorem condExp_seqPrefix_ae_eq {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {Q : Measure (ℕ → X)} [IsProbabilityMeasure Q] {T : ℕ} (t : Fin T)
    (hPhi_int : Integrable (fun ω ↦ Phi (ω t.1)) Q) :
    Q[fun ω' ↦ Phi (ω' t.1) | seqFiltration X t.1] =ᵐ[Q]
      ((Q.map (seqPrefix T))[fun y ↦ Phi (y t) | finFiltration X T t.1]) ∘ seqPrefix T := by
  let Q' := Q.map (seqPrefix T)
  have : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_seqPrefix T).aemeasurable).mpr inferInstance
  have hPhi_comp : (fun y : Fin T → X ↦ Phi (y t)) ∘ seqPrefix T = fun ω ↦ Phi (ω t.1) := by
    ext ω; simp [seqPrefix_apply]
  have hPhi_fin : Integrable (fun y : Fin T → X ↦ Phi (y t)) Q' :=
    (integrable_map_measure (hPhi.comp (measurable_pi_apply t)).aestronglyMeasurable
      (measurable_seqPrefix T).aemeasurable).mpr (hPhi_comp ▸ hPhi_int)
  let E' : (Fin T → X) → Fin m → ℝ := Q'[fun y ↦ Phi (y t) | finFiltration X T t.1]
  have hE'_sm : StronglyMeasurable E' :=
    stronglyMeasurable_condExp.mono ((finFiltration X T).le t.1)
  have hE'_int : Integrable (E' ∘ seqPrefix T) Q := (integrable_map_measure
    hE'_sm.aestronglyMeasurable (measurable_seqPrefix T).aemeasurable).mp integrable_condExp
  let q : (Fin t.1 → X) → Fin (min t.1 T) → X :=
    fun z i ↦ z ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_left t.1 T)⟩
  let p : (Fin (min t.1 T) → X) → Fin t.1 → X :=
    fun z i ↦ z ⟨i.1, lt_of_lt_of_le i.isLt (le_min le_rfl t.isLt.le)⟩
  have hE'_strong : StronglyMeasurable[seqFiltration X t.1] (E' ∘ seqPrefix T) := by
    have hle : (finFiltration X T t.1).comap (seqPrefix T) ≤ seqFiltration X t.1 := by
      have h : finPrefix T t.1 ∘ seqPrefix T = q ∘ seqPrefix (X := X) t.1 := by
        ext ω i; simp [q, finPrefix_apply, seqPrefix_apply]
      rw [seqFiltration_apply, finFiltration_apply, MeasurableSpace.comap_comp, h,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Measurable.comap_le (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    exact stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le hle)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((seqFiltration X).le t.1) hPhi_int
    (fun _ _ _ ↦ hE'_int.integrableOn) ?_ hE'_strong.aestronglyMeasurable).symm
  rintro B hB -; rw [seqFiltration_apply] at hB; obtain ⟨C, hC_meas, rfl⟩ := hB
  let B' : Set (Fin T → X) := finPrefix T t.1 ⁻¹' (p ⁻¹' C)
  have hB'_filt : MeasurableSet[finFiltration X T t.1] B' := by
    rw [finFiltration_apply]
    exact ⟨p ⁻¹' C, hC_meas.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _), rfl⟩
  have hB'_meas := (finFiltration X T).le t.1 _ hB'_filt
  have hpre : seqPrefix (X := X) t.1 ⁻¹' C = seqPrefix T ⁻¹' B' := by
    ext ω; simp only [Set.mem_preimage, B']
    exact iff_of_eq (congrArg (· ∈ C) (by ext i; simp [p, finPrefix_apply, seqPrefix_apply]))
  have hL : ∫ x in seqPrefix T ⁻¹' B', E' (seqPrefix T x) ∂Q = ∫ y in B', E' y ∂Q' :=
    (setIntegral_map hB'_meas hE'_sm.aestronglyMeasurable
      (measurable_seqPrefix T).aemeasurable).symm
  have hR : ∫ x in seqPrefix T ⁻¹' B', Phi (x t.1) ∂Q = ∫ y in B', Phi (y t) ∂Q' := by
    rw [← hPhi_comp]
    exact (setIntegral_map hB'_meas (hPhi.comp (measurable_pi_apply t)).aestronglyMeasurable
      (measurable_seqPrefix T).aemeasurable).symm
  rw [hpre]
  change ∫ x in seqPrefix T ⁻¹' B', E' (seqPrefix T x) ∂Q =
    ∫ x in seqPrefix T ⁻¹' B', Phi (x t.1) ∂Q
  rw [hL, hR]; exact setIntegral_condExp ((finFiltration X T).le t.1) hPhi_fin hB'_filt

theorem seqCoarseMeasure_mem_condHyp [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (θ : InfTreeNonRoot (coarseDim Phi S) → X × ℝ) (hθ : θ ∈ InfTreeParam Phi S) :
    seqCoarseMeasure Phi S θ hθ ∈ condHyp Phi S := by
  let Q := seqCoarseMeasure Phi S θ hθ
  have := isProbabilityMeasure_seqCoarseMeasure Phi S θ hθ
  refine mem_condHyp_iff.mpr ⟨inferInstance, fun t ↦ ?_⟩
  have hQ'_mem := finTreeMeasure_mem_finCondHyp hPhi
    (infTreeRestrict_mem_finTreeParamSet (t + 1) hθ)
  have hmap := seqCoarseMeasure_map_seqPrefix Phi S θ hθ (t + 1)
  have hPhi_int : Integrable (fun ω : ℕ → X ↦ Phi (ω t)) Q := by
    rw [show (fun ω : ℕ → X ↦ Phi (ω t)) =
        (fun y : Fin (t + 1) → X ↦ Phi (y (Fin.last t))) ∘ seqPrefix (t + 1) from
      funext fun ω ↦ by simp [seqPrefix_apply]]
    exact (integrable_map_measure
      (hPhi.comp (measurable_pi_apply (Fin.last t))).aestronglyMeasurable
      (measurable_seqPrefix (t + 1)).aemeasurable).mp
      (hmap ▸ ((mem_finCondHyp_iff.mp hQ'_mem).2 (Fin.last t)).1)
  refine ⟨hPhi_int, ?_⟩
  have hcond := condExp_seqPrefix_ae_eq hPhi (Q := Q) (Fin.last t) hPhi_int
  have hE'_ae := hmap ▸ ((mem_finCondHyp_iff.mp hQ'_mem).2 (Fin.last t)).2
  filter_upwards [hcond, ae_of_ae_map (measurable_seqPrefix (t + 1)).aemeasurable hE'_ae] with
    ω hω_eq hω_S
  change Q[fun ω' ↦ Phi (ω' (Fin.last t).1) | seqFiltration X (Fin.last t).1] ω ∈ S
  rwa [hω_eq]

/-- Inclusion of infinite-horizon coarsened hypotheses (`lemma:coarse`, infinite case). -/
theorem seqCoarseHyp_subset_condHyp [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) (S : Set (Fin m → ℝ)) :
    seqCoarseHyp Phi S ⊆ condHyp Phi S := by
  rintro Q ⟨θ, hθ, rfl⟩; exact seqCoarseMeasure_mem_condHyp hPhi θ hθ

/-- Borel measurability of the finite tree parameter space `Θ_T` (`lemma:ThBor`). -/
theorem measurableSet_finTreeParamSet [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : MeasurableSet S) (hS_conv : Convex ℝ S) (T : ℕ) :
    MeasurableSet (finTreeParamSet Phi S T) := by
  have heq : finTreeParamSet Phi S T =
      (⋂ v, (fun θ ↦ (θ v).1) ⁻¹' effDomain Phi S) ∩
      ((⋂ v, (fun θ ↦ (θ v).2) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      (⋂ u : FinTreeInternal (coarseDim Phi S) T,
        {θ | ∑ j, (θ (finTreeChild u j)).2 = 1} ∩
        ({θ | ∑ j, (θ (finTreeChild u j)).2 • Phi (θ (finTreeChild u j)).1 ∈ S} ∩
        ⋂ j, ⋂ k, {θ | j ≠ k → (θ (finTreeChild u j)).1 ≠ (θ (finTreeChild u k)).1}))) := by
    ext θ
    simp only [mem_finTreeParamSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, Function.Injective]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u ↦ ⟨(h3 u).1, (h3 u).2.1,
        fun j k hjk heq ↦ hjk ((h3 u).2.2 heq)⟩⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u ↦ ⟨(h3 u).1, (h3 u).2.1,
        fun j k heq ↦ not_not.mp fun hne ↦ (h3 u).2.2 j k hne heq⟩⟩⟩
  rw [heq]
  refine (MeasurableSet.iInter fun v ↦ (measurableSet_effDomain hPhi hS_conv).preimage
      (measurable_fst.comp (measurable_pi_apply v))).inter
    ((MeasurableSet.iInter fun v ↦ measurableSet_Icc.preimage
      (measurable_snd.comp (measurable_pi_apply v))).inter
      (MeasurableSet.iInter fun u ↦ MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · exact (measurableSet_singleton 1).preimage (Finset.measurable_sum _ fun j _ ↦
      measurable_snd.comp (measurable_pi_apply (finTreeChild u j)))
  · exact hS.preimage (Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.smul
      (f := fun θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ ↦ (θ (finTreeChild u j)).2)
      (g := fun θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ ↦ Phi (θ (finTreeChild u j)).1)
      (measurable_snd.comp (measurable_pi_apply (finTreeChild u j)))
      (hPhi.comp (measurable_fst.comp (measurable_pi_apply (finTreeChild u j)))))
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [ne_eq, hjk, not_false_eq_true, forall_const]
      exact (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply (finTreeChild u j)))
        (measurable_fst.comp (measurable_pi_apply (finTreeChild u k)))).compl

/-- `Θ_T` is a standard Borel space whenever `X` is standard Borel and `S` is Borel convex
(`lemma:ThBor`). -/
theorem standardBorelSpace_finTreeParamSet [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : MeasurableSet S) (hS_conv : Convex ℝ S) (T : ℕ) :
    StandardBorelSpace (finTreeParamSet Phi S T) :=
  (measurableSet_finTreeParamSet hPhi hS hS_conv T).standardBorel

end CoarseAndBorel

end Papers.arxiv_2606_06769
