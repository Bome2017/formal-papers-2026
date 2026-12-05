module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14247.PreliminaryBound
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Strict Containment, Double Counting, and the Hyperplane Case `ℓ = m - 1`

Formalizes the first half of Section 4 of Datta, Dutta, and Johnsen, *Towards the characterization
of minimum weight codewords of Schubert codes*, `arXiv:2603.14247v2`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Definition (L815–822): strict containment `Ω_{α'}(ℓ, W_{m-1}, B₁) ≤ Ω_α(ℓ, V_m, B)` and the
   family `strictContainedFamily` (`𝔖_α(ℓ, V_m, B)`), together with its basis-independent
   characterization `{L ∈ Ω_α(b) | L.submodule ≤ W}` and injectivity in `W`.
2. Remark `\label{salpha}`: basis extension `bExt` of `b₁` preserving `Ω_α`,
   `pluckerSchubertSubspace`, Schubert hyperplanes, and Schubert decomposability, plus parts (a)
   and (b) for hyperplane containment and restriction.
3. Proposition `\label{prop1}`: exact cardinality `\label{eq}` of `strictContainedFamily` and
   fiber lower bound `\label{ineq}` for every `L ∈ Ω_α(b)`.
4. Lemma `\label{dc}`: double counting upper bound on hyperplane sections of `Ω_α(b)` in both
   `ℕ` (multiplication) and `ℝ` (division) forms.
5. Remark `\label{trivialcases}` (II): complete unconditional resolution of the case `ℓ = m - 1`
   (section bound, exact cardinality for `1 ≤ ℓ`, and Schubert decomposability of every Schubert
   hyperplane).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### Auxiliary Lemmas on `qBinom`, Subspaces, and Schubert Indices -/

private lemma qBinom_one_right_eq_div {q n : ℕ} (hq : 1 < q) :
    qBinom q n 1 = (q ^ n - 1) / (q - 1) := by
  rw [← qBinom_one_right_mul_sub_one q n, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq)]

private lemma qBinom_one_right_mono {q n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    qBinom q n₁ 1 ≤ qBinom q n₂ 1 := by
  rw [qBinom_one_right, qBinom_one_right]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma natCard_hyperplanes_containing [Fintype K] [FiniteDimensional K V] {m : ℕ}
    (hm : 1 ≤ m) (hmV : Module.finrank K V = m) (U : Submodule K V)
    (hU : Module.finrank K U ≤ m - 1) :
    Nat.card {W : Submodule K V // U ≤ W ∧ Module.finrank K W = m - 1} =
      qBinom (Fintype.card K) (m - Module.finrank K U) 1 := by
  have htop : Module.finrank K (⊤ : Submodule K V) = m := (finrank_top K V).trans hmV
  have h1 : 1 ≤ m - Module.finrank K U := by omega
  have heq : {W : Submodule K V // U ≤ W ∧ Module.finrank K W = m - 1} ≃
      {W : Submodule K V // U ≤ W ∧ W ≤ ⊤ ∧
        Module.finrank K W = Module.finrank K U + ((m - 1) - Module.finrank K U)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp only [le_top, true_and, Nat.add_sub_of_le hU]
  rw [Nat.card_congr heq, Submodule.natCard_le_and_le_and_finrank_eq (u := U) (a := ⊤) le_top,
    htop, Nat.card_eq_fintype_card,
    show (m - 1) - Module.finrank K U = (m - Module.finrank K U) - 1 by omega,
    qBinom_symm (Fintype.card K) h1]

private lemma apply_eq_sub_add_of_lastGapIndex_lt {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {i : Fin ℓ} (hi : lastGapIndex α < (i : ℕ)) :
    (α i : ℕ) = m - ℓ + (i : ℕ) := by
  have hk₁ := lastGapIndex_add_one_lt hnc; have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have h1 := apply_eq_of_lastGapIndex_lt hnc hi
  have h2 := apply_eq_of_lastGapIndex_lt hnc
    (i := ⟨ℓ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) (by change lastGapIndex α < ℓ - 1; omega)
  rw [hlast] at h2
  change m - 1 = (α ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) + (ℓ - 1 - (lastGapIndex α + 1)) at h2
  have := i.isLt; omega

/-- For non-consecutive `α` and `i ≤ lastGapIndex α`, `(α i : ℕ) + 1 < (m - 1) + 1`. -/
theorem val_add_one_lt_pred_succ_of_le_lastGapIndex {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α) {i : Fin ℓ} (hi : (i : ℕ) ≤ lastGapIndex α) :
    (α i : ℕ) + 1 < (m - 1) + 1 := by
  have hk₁ := lastGapIndex_add_one_lt hnc; have hgap := gap_at_lastGapIndex hnc
  have hle : (α i : ℕ) ≤ (α ⟨lastGapIndex α, Nat.lt_of_succ_lt hk₁⟩ : ℕ) :=
    Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr hi))
  have := (α ⟨lastGapIndex α + 1, hk₁⟩).isLt; omega

/-! ### 1. Definition (L815–822): Strict Containment and `𝔖_α(ℓ, V_m, B)` -/

section StrictContainmentDef

/-- Definition (L815–822): `Ω_{α'}(ℓ, W, b₁)` is strictly contained in `Ω_α(ℓ, V, b)` when
`dim W = m - 1`, `W_{α_i} = V_{α_i}` for all `i ≤ lastGapIndex α`, and `V_{α_k} ≤ W`. -/
def IsStrictlyContainedSchubert {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) (W : Submodule K V) (b₁ : Module.Basis (Fin (m - 1)) K W) : Prop :=
  Module.finrank K W = m - 1 ∧
    b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W ∧
    ∀ (i : Fin ℓ) (hi : (i : ℕ) ≤ lastGapIndex α),
      (b₁.flag ⟨(α i : ℕ) + 1, val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi⟩).map
        W.subtype = b.flag (α i).succ

/-- Definitional unfolding of `IsStrictlyContainedSchubert`. -/
theorem isStrictlyContainedSchubert_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) (W : Submodule K V)
    (b₁ : Module.Basis (Fin (m - 1)) K W) :
    IsStrictlyContainedSchubert b α hnc W b₁ =
      (Module.finrank K W = m - 1 ∧
        b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W ∧
        ∀ (i : Fin ℓ) (hi : (i : ℕ) ≤ lastGapIndex α),
          (b₁.flag ⟨(α i : ℕ) + 1, val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi⟩).map
            W.subtype = b.flag (α i).succ) := by rfl

/-- Unfolding equivalence for `IsStrictlyContainedSchubert`. -/
theorem isStrictlyContainedSchubert_iff {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {hnc : ¬ IsConsecutive α} {W : Submodule K V}
    {b₁ : Module.Basis (Fin (m - 1)) K W} :
    IsStrictlyContainedSchubert b α hnc W b₁ ↔
      Module.finrank K W = m - 1 ∧
        b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W ∧
        ∀ (i : Fin ℓ) (hi : (i : ℕ) ≤ lastGapIndex α),
          (b₁.flag ⟨(α i : ℕ) + 1, val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi⟩).map
            W.subtype = b.flag (α i).succ := Iff.rfl

/-- Definition (L815–822): the family `𝔖_α(ℓ, V_m, B)` of Schubert subvarieties
`Ω_{α'}(ℓ, W, b₁)` strictly contained in `Ω_α(ℓ, V_m, B)`, realized as subsets of
`Grassmannian K ℓ V`. -/
def strictContainedFamily {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) : Set (Set (Grassmannian K ℓ V)) :=
  {S | ∃ (W : Submodule K V) (b₁ : Module.Basis (Fin (m - 1)) K W),
    IsStrictlyContainedSchubert b α hnc W b₁ ∧
    S = Grassmannian.map W.subtype W.injective_subtype ''
      Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc)}

/-- Definitional unfolding of `strictContainedFamily`. -/
theorem strictContainedFamily_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) :
    strictContainedFamily b α hnc =
      {S | ∃ (W : Submodule K V) (b₁ : Module.Basis (Fin (m - 1)) K W),
        IsStrictlyContainedSchubert b α hnc W b₁ ∧
        S = Grassmannian.map W.subtype W.injective_subtype ''
          Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc)} := by rfl

/-- Membership characterization of `strictContainedFamily`. -/
theorem mem_strictContainedFamily_iff {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {hnc : ¬ IsConsecutive α} {S : Set (Grassmannian K ℓ V)} :
    S ∈ strictContainedFamily b α hnc ↔
      ∃ (W : Submodule K V) (b₁ : Module.Basis (Fin (m - 1)) K W),
        IsStrictlyContainedSchubert b α hnc W b₁ ∧
        S = Grassmannian.map W.subtype W.injective_subtype ''
          Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc) := Iff.rfl

/-- Under `α_{ℓ - 1} = m - 1`, Schubert conditions at `i > lastGapIndex α` hold automatically for
every `L : Grassmannian K ℓ V`, so membership in `Ω_α(b)` depends only on `i ≤ lastGapIndex α`. -/
theorem mem_schubertSubvariety_iff_le_lastGapIndex {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : Grassmannian K ℓ V) :
    L ∈ Grassmannian.schubertSubvariety b α ↔
      ∀ i : Fin ℓ, (i : ℕ) ≤ lastGapIndex α →
        (i : ℕ) + 1 ≤ Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  rw [Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : (i : ℕ) ≤ lastGapIndex α
  · exact h i hi
  · have hαi := apply_eq_sub_add_of_lastGapIndex_lt hnc hlast (Nat.lt_of_not_ge hi)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.submodule (b.flag (α i).succ)
    have hfinV : Module.finrank K V = m :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
    have hsup : Module.finrank K ↥(L.submodule ⊔ b.flag (α i).succ) ≤ m :=
      (Submodule.finrank_le _).trans_eq hfinV
    have hfinF : Module.finrank K (b.flag (α i).succ) = (α i : ℕ) + 1 := b.finrank_flag _
    have hℓm := lt_of_not_isConsecutive hnc
    rw [L.finrank_submodule, hfinF, hαi] at hadd; omega

/-- Under `α_{ℓ - 1} = m - 1`, any strictly contained `Ω_{α'}(ℓ, W, b₁)` equals the subset
`{L ∈ Ω_α(b) | L.submodule ≤ W}` independently of `b₁`. -/
theorem map_schubertSubvariety_stepPred_eq_filter_le {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {W : Submodule K V} {b₁ : Module.Basis (Fin (m - 1)) K W}
    (hsc : IsStrictlyContainedSchubert b α hnc W b₁) :
    Grassmannian.map W.subtype W.injective_subtype ''
        Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc) =
      {L ∈ Grassmannian.schubertSubvariety b α | L.submodule ≤ W} := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K W := Module.Finite.of_basis b₁
  rcases hsc with ⟨hfinW, _, hflag⟩
  have hflag' : ∀ (i : Fin ℓ) (hi : (i : ℕ) ≤ lastGapIndex α),
      (b₁.flag (schubertStepPred α hnc i).succ).map W.subtype = b.flag (α i).succ := fun i hi ↦ by
    have heq : (schubertStepPred α hnc i).succ =
        ⟨(α i : ℕ) + 1, val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi⟩ := by
      ext; simp [schubertStepPred_apply_of_le hnc hi]
    rw [heq]; exact hflag i hi
  ext L; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L', hL', rfl⟩
    refine ⟨(mem_schubertSubvariety_iff_le_lastGapIndex b hnc hlast _).mpr fun i hi ↦ ?_,
      by rw [Grassmannian.map_submodule]; exact Submodule.map_subtype_le _ _⟩
    have h1 := (Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag b₁
      (schubertStepPred α hnc) L').mp hL' i
    rw [Grassmannian.map_submodule, ← hflag' i hi, ← Submodule.map_inf _ W.injective_subtype,
      (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).symm.finrank_eq]
    exact h1
  · rintro ⟨hL, hLW⟩
    let W' : Submodule K W := L.submodule.comap W.subtype
    have hW'_map : W'.map W.subtype = L.submodule :=
      Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
    let eW : W' ≃ₗ[K] L.submodule :=
      (Submodule.equivMapOfInjective W.subtype W.injective_subtype W').trans
        (LinearEquiv.ofEq _ _ hW'_map)
    let L' : Grassmannian K ℓ W :=
      ⟨W', ⟨eW.symm.finiteDimensional, by rw [eW.finrank_eq]; exact L.finrank_submodule⟩⟩
    refine ⟨L', ?_, Grassmannian.ext (by rw [Grassmannian.map_submodule]; exact hW'_map)⟩
    rw [Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag]; intro i
    by_cases hi : (i : ℕ) ≤ lastGapIndex α
    · have h1 := (Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag b α L).mp hL i
      have hdim : Module.finrank K ↥(W' ⊓ b₁.flag (schubertStepPred α hnc i).succ) =
          Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) := by
        rw [← hW'_map, ← hflag' i hi, ← Submodule.map_inf _ W.injective_subtype]
        exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq
      change _ ≤ Module.finrank K ↥(W' ⊓ _)
      rw [hdim]; exact h1
    · have hgt := Nat.lt_of_not_ge hi
      have hαi := apply_eq_sub_add_of_lastGapIndex_lt hnc hlast hgt
      have hα'i := schubertStepPred_apply_of_gt hnc hgt
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq L'.submodule
        (b₁.flag (schubertStepPred α hnc i).succ)
      have hsup : Module.finrank K ↥(L'.submodule ⊔ b₁.flag (schubertStepPred α hnc i).succ) ≤
          m - 1 := (Submodule.finrank_le _).trans_eq hfinW
      have hfinF : Module.finrank K (b₁.flag (schubertStepPred α hnc i).succ) =
          (schubertStepPred α hnc i : ℕ) + 1 := b₁.finrank_flag _
      have hℓm := lt_of_not_isConsecutive hnc
      rw [L'.finrank_submodule, hfinF, hα'i, hαi] at hadd; omega

/-- Every `(m - 1)`-dimensional subspace `W` containing `V_{α_k}` admits a basis `b₁` witnessing
`IsStrictlyContainedSchubert b α hnc W b₁`. -/
theorem exists_basis_isStrictlyContainedSchubert {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) {W : Submodule K V}
    (hfinW : Module.finrank K W = m - 1)
    (hVW : b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W) :
    ∃ b₁ : Module.Basis (Fin (m - 1)) K W, IsStrictlyContainedSchubert b α hnc W b₁ := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hk₀ := Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)
  set d : ℕ := (α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1
  have hd_le : d ≤ m - 1 :=
    Nat.le_of_lt_succ (val_add_one_lt_pred_succ_of_le_lastGapIndex hnc le_rfl)
  have hd_le_m : d ≤ m := le_trans hd_le (Nat.sub_le m 1)
  let u : Fin d → W := fun j ↦ ⟨b ⟨j.1, lt_of_lt_of_le j.isLt hd_le_m⟩,
    hVW (b.self_mem_flag (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; exact j.isLt)))⟩
  have hu_li : LinearIndependent K u :=
    LinearIndependent.of_comp W.subtype
      (b.linearIndependent.comp (fun j : Fin d ↦ (⟨j.1, lt_of_lt_of_le j.isLt hd_le_m⟩ : Fin m))
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  let U : Submodule K W := Submodule.span K (Set.range u)
  have hfinU : Module.finrank K U = d := (finrank_span_eq_card hu_li).trans (Fintype.card_fin d)
  let bU : Module.Basis (Fin d) K U := Module.Basis.span hu_li
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  have haddC := Submodule.finrank_sup_add_finrank_inf_eq U C
  rw [hUC.sup_eq_top, hUC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinW, hfinU] at haddC
  let bC : Module.Basis (Fin ((m - 1) - d)) K C := Module.finBasisOfFinrankEq K C (by omega)
  let eSum : Fin d ⊕ Fin ((m - 1) - d) ≃ Fin (m - 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd_le))
  let b₁ : Module.Basis (Fin (m - 1)) K W :=
    ((bU.prod bC).map (Submodule.prodEquivOfIsCompl U C hUC)).reindex eSum
  have hb₁_lt : ∀ j : Fin d, (b₁ ⟨j.1, lt_of_lt_of_le j.isLt hd_le⟩ : V) =
      b ⟨j.1, lt_of_lt_of_le j.isLt hd_le_m⟩ := fun j ↦ by
    have heq : eSum.symm ⟨j.1, lt_of_lt_of_le j.isLt hd_le⟩ = Sum.inl j := by
      apply eSum.injective; rw [Equiv.apply_symm_apply]; ext; simp [eSum]
    rw [show b₁ ⟨j.1, lt_of_lt_of_le j.isLt hd_le⟩ =
      ((bU.prod bC).map (Submodule.prodEquivOfIsCompl U C hUC))
        (eSum.symm ⟨j.1, lt_of_lt_of_le j.isLt hd_le⟩) from Module.Basis.reindex_apply _ _ _,
      heq, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.coe_inl, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
    change ((bU j : W) : V) = _; rw [Module.Basis.span_apply]
  refine ⟨b₁, hfinW, hVW, fun i hi ↦ ?_⟩
  have hαi_le : (α i : ℕ) + 1 ≤ d :=
    Nat.succ_le_succ (Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr hi)))
  rw [Module.Basis.flag, Module.Basis.flag, Submodule.map_span]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, Fin.lt_def, Fin.val_castSucc,
    exists_exists_and_eq_and]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨⟨t.1, lt_of_lt_of_le (lt_of_lt_of_le ht hαi_le) hd_le_m⟩, ht,
      (hb₁_lt ⟨t.1, lt_of_lt_of_le ht hαi_le⟩).symm.trans htx⟩,
    fun ⟨t, ht, htx⟩ ↦ ⟨⟨t.1, lt_of_lt_of_le (lt_of_lt_of_le ht hαi_le) hd_le⟩, ht,
      (hb₁_lt ⟨t.1, lt_of_lt_of_le ht hαi_le⟩).trans htx⟩⟩

/-- Basis-independent description of `strictContainedFamily` under `α_{ℓ - 1} = m - 1`. -/
theorem mem_strictContainedFamily_iff_exists_hyperplane {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {S : Set (Grassmannian K ℓ V)} :
    S ∈ strictContainedFamily b α hnc ↔
      ∃ W : Submodule K V,
        b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W ∧
        Module.finrank K W = m - 1 ∧
        S = {L ∈ Grassmannian.schubertSubvariety b α | L.submodule ≤ W} := by
  constructor
  · rintro ⟨W, b₁, hsc, rfl⟩
    exact ⟨W, hsc.2.1, hsc.1, map_schubertSubvariety_stepPred_eq_filter_le b hnc hlast hsc⟩
  · rintro ⟨W, hVW, hfinW, rfl⟩
    obtain ⟨b₁, hsc⟩ := exists_basis_isStrictlyContainedSchubert b hnc hfinW hVW
    exact ⟨W, b₁, hsc, (map_schubertSubvariety_stepPred_eq_filter_le b hnc hlast hsc).symm⟩

/-- Every element of `strictContainedFamily b α hnc` is a subset of `Ω_α(b)`. -/
theorem subset_schubertSubvariety_of_mem_strictContainedFamily {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {S : Set (Grassmannian K ℓ V)} (hS : S ∈ strictContainedFamily b α hnc) :
    S ⊆ Grassmannian.schubertSubvariety b α := by
  rcases (mem_strictContainedFamily_iff_exists_hyperplane b hnc hlast).mp hS with ⟨_, _, _, rfl⟩
  exact fun _ hL ↦ hL.1

/-- Distinct `(m - 1)`-dimensional subspaces `W₁, W₂` containing `V_{α_k}` cut out distinct
subsets `{L ∈ Ω_α(b) | L.submodule ≤ W}` of `Ω_α(b)`. -/
theorem hyperplane_eq_of_filter_le_eq {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {W₁ W₂ : Submodule K V}
    (hVW₁ : b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W₁)
    (hVW₂ : b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W₂)
    (hfin₁ : Module.finrank K W₁ = m - 1) (hfin₂ : Module.finrank K W₂ = m - 1)
    (heq : {L ∈ Grassmannian.schubertSubvariety b α | L.submodule ≤ W₁} =
      {L ∈ Grassmannian.schubertSubvariety b α | L.submodule ≤ W₂}) :
    W₁ = W₂ := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  by_contra hne
  have hnot_le : ¬ W₁ ≤ W₂ := fun hle ↦
    hne (Submodule.eq_of_le_of_finrank_eq hle (hfin₁.trans hfin₂.symm))
  obtain ⟨x, hx₁, hx₂⟩ : ∃ x ∈ W₁, x ∉ W₂ := by
    by_contra! hall; exact hnot_le fun y hy ↦ hall y hy
  have hk₁ := lastGapIndex_add_one_lt hnc; have hk₀ := Nat.lt_of_succ_lt hk₁
  have hℓm := lt_of_not_isConsecutive hnc
  let k := lastGapIndex α
  let v : Fin (k + 1) → V := fun j ↦ b (α ⟨j.1, lt_trans j.isLt hk₁⟩)
  have hv_li : LinearIndependent K v :=
    b.linearIndependent.comp (fun j : Fin (k + 1) ↦ α ⟨j.1, lt_trans j.isLt hk₁⟩)
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (α.injective h))
  let U : Submodule K V := Submodule.span K (Set.range v)
  have hUV : U ≤ b.flag (α ⟨k, hk₀⟩).succ := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact b.self_mem_flag (Fin.lt_def.mpr (by
      rw [Fin.val_castSucc]
      exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (α.monotone
        (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.isLt))))))
  have hfinU : Module.finrank K U = k + 1 :=
    (finrank_span_eq_card hv_li).trans (Fintype.card_fin (k + 1))
  have hxU : x ∉ U := fun h ↦ hx₂ (hVW₂ (hUV h))
  have hx0 : x ≠ 0 := fun h0 ↦ hxU (h0 ▸ U.zero_mem)
  let U' : Submodule K V := U ⊔ K ∙ x
  have hU'W₁ : U' ≤ W₁ := sup_le (le_trans hUV hVW₁)
    ((Submodule.span_singleton_le_iff_mem x W₁).mpr hx₁)
  have hUinf : U ⊓ (K ∙ x) = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hyU, hyx⟩
    rcases Submodule.mem_span_singleton.mp hyx with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using U.smul_mem c⁻¹ hyU) hxU
  have hfinU' : Module.finrank K U' = k + 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ x)
    rw [hUinf, finrank_bot, add_zero, hfinU, finrank_span_singleton hx0] at hadd; omega
  let U₁ : Submodule K W₁ := U'.comap W₁.subtype
  have hU₁_map : U₁.map W₁.subtype = U' :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hfinU₁ : Module.finrank K U₁ = k + 2 := by
    rw [(Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype U₁).finrank_eq, hU₁_map]
    exact hfinU'
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U₁
  have haddC := Submodule.finrank_sup_add_finrank_inf_eq U₁ C
  rw [hUC.sup_eq_top, hUC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfin₁, hfinU₁] at haddC
  obtain ⟨D, hDC, hfinD⟩ := Submodule.exists_le_and_finrank_eq C (show ℓ - (k + 2) ≤ _ by omega)
  let L₁ : Submodule K W₁ := U₁ ⊔ D
  have hU₁D : U₁ ⊓ D = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left U₁ hDC) hUC.inf_eq_bot.le)
  have hfinL₁ : Module.finrank K L₁ = ℓ := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U₁ D
    rw [hU₁D, finrank_bot, add_zero, hfinU₁, hfinD] at hadd
    change Module.finrank K ↥(U₁ ⊔ D) = ℓ; omega
  let Lsub : Submodule K V := L₁.map W₁.subtype
  have hfinLsub : Module.finrank K Lsub = ℓ :=
    (Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype L₁).symm.finrank_eq.trans hfinL₁
  let L : Grassmannian K ℓ V := ⟨Lsub, ⟨inferInstance, hfinLsub⟩⟩
  have hU'L : U' ≤ L.submodule := by rw [← hU₁_map]; exact Submodule.map_mono le_sup_left
  have hLmem : L ∈ Grassmannian.schubertSubvariety b α := by
    rw [mem_schubertSubvariety_iff_le_lastGapIndex b hnc hlast]; intro i hi
    let w : Fin (i.1 + 1) → V := fun j ↦ b (α ⟨j.1, lt_of_lt_of_le j.isLt (by omega)⟩)
    have hw_li : LinearIndependent K w :=
      b.linearIndependent.comp (fun j : Fin (i.1 + 1) ↦ α ⟨j.1, lt_of_lt_of_le j.isLt (by omega)⟩)
        fun _ _ h ↦ Fin.ext (Fin.mk.inj (α.injective h))
    have hspan_le : Submodule.span K (Set.range w) ≤ L.submodule ⊓ b.flag (α i).succ := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      refine ⟨hU'L (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩)), ?_⟩
      exact b.self_mem_flag (Fin.lt_def.mpr (by
        rw [Fin.val_castSucc]
        exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (α.monotone
          (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.isLt))))))
    exact ((finrank_span_eq_card hw_li).trans (Fintype.card_fin (i.1 + 1))) ▸
      Submodule.finrank_mono hspan_le
  have hL_in_1 : L ∈ {L ∈ Grassmannian.schubertSubvariety b α | L.submodule ≤ W₁} :=
    ⟨hLmem, Submodule.map_subtype_le _ _⟩
  rw [heq] at hL_in_1
  exact hx₂ (hL_in_1.2 (hU'L (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))))

end StrictContainmentDef

/-! ### 2. Remark `\label{salpha}`: Basis Extension and Hyperplane Restriction -/

section RemarkSalpha

/-- Remark `\label{salpha}` (core basis extension): extending `b₁` of `W` to a basis `bExt` of `V`
preserves `Ω_α`, `pluckerSchubertSubspace`, Schubert hyperplanes, and Schubert decomposability,
while identifying `W` with `hyperplaneSubmodule bExt` and `b₁` with `truncBasis bExt`. -/
theorem exists_extendedBasis_of_isStrictlyContainedSchubert {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {W : Submodule K V} {b₁ : Module.Basis (Fin (m - 1)) K W}
    (hsc : IsStrictlyContainedSchubert b α hnc W b₁) :
    ∃ bExt : Module.Basis (Fin m) K V,
      hyperplaneSubmodule bExt = W ∧
      (∀ i : Fin (m - 1), ((truncBasis bExt i : hyperplaneSubmodule bExt) : V) = (b₁ i : V)) ∧
      (∀ i : Fin ℓ, (i : ℕ) ≤ lastGapIndex α → bExt.flag (α i).succ = b.flag (α i).succ) ∧
      Grassmannian.schubertSubvariety bExt α = Grassmannian.schubertSubvariety b α ∧
      Grassmannian.pluckerSchubertSubspace bExt α = Grassmannian.pluckerSchubertSubspace b α ∧
      Grassmannian.map (hyperplaneSubmodule bExt).subtype
          (hyperplaneSubmodule bExt).injective_subtype ''
          Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) =
        Grassmannian.map W.subtype W.injective_subtype ''
          Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc) ∧
      (∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
        Grassmannian.IsSchubertHyperplane bExt α P ↔ Grassmannian.IsSchubertHyperplane b α P) ∧
      (∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
        Grassmannian.IsSchubertDecomposableHyperplane bExt α P ↔
          Grassmannian.IsSchubertDecomposableHyperplane b α P) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hℓ := two_le_of_not_isConsecutive hnc; have hℓm := lt_of_not_isConsecutive hnc
  have hm1 : 1 ≤ m := by omega
  rcases hsc with ⟨hfinW, hVW, hflag⟩
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  have hfinV : Module.finrank K V = m :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have haddC := Submodule.finrank_sup_add_finrank_inf_eq W C
  rw [hWC.sup_eq_top, hWC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinV, hfinW] at haddC
  let bC : Module.Basis (Fin 1) K C := Module.finBasisOfFinrankEq K C (by omega)
  let eSum : Fin (m - 1) ⊕ Fin 1 ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm1))
  let bExt : Module.Basis (Fin m) K V :=
    ((b₁.prod bC).map (Submodule.prodEquivOfIsCompl W C hWC)).reindex eSum
  have hbExt_lt : ∀ i : Fin (m - 1),
      bExt ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ = (b₁ i : V) := fun i ↦ by
    have heq : eSum.symm ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ = Sum.inl i := by
      apply eSum.injective; rw [Equiv.apply_symm_apply]; ext; simp [eSum]
    rw [show bExt ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ =
      ((b₁.prod bC).map (Submodule.prodEquivOfIsCompl W C hWC))
        (eSum.symm ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩) from
      Module.Basis.reindex_apply _ _ _, heq, Module.Basis.map_apply, Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
  have htrunc : ∀ i : Fin (m - 1),
      ((truncBasis bExt i : hyperplaneSubmodule bExt) : V) = (b₁ i : V) := fun i ↦
    (coe_truncBasis_apply bExt i).trans (hbExt_lt i)
  have hhyp : hyperplaneSubmodule bExt = W := by
    rw [hyperplaneSubmodule_def, Module.Basis.flag]
    have himg : bExt '' {t : Fin m | t.castSucc < ⟨m - 1, Nat.sub_lt_succ m 1⟩} =
        W.subtype '' Set.range b₁ := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Set.mem_range,
        Submodule.coe_subtype, exists_exists_eq_and]
      exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨⟨t.1, ht⟩, by rw [← hbExt_lt ⟨t.1, ht⟩]; exact htx⟩,
        fun ⟨i, hix⟩ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩, i.isLt,
          (hbExt_lt i).trans hix⟩⟩
    rw [himg, ← Submodule.map_span, b₁.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hflag_eq : ∀ j : Fin ((m - 1) + 1),
      bExt.flag ⟨j.1, by have := j.isLt; omega⟩ = (b₁.flag j).map W.subtype := fun j ↦ by
    rw [Module.Basis.flag, Module.Basis.flag, Submodule.map_span]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc,
      Submodule.coe_subtype, exists_exists_and_eq_and]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨⟨t.1, lt_of_lt_of_le ht (Nat.le_of_lt_succ j.isLt)⟩, ht, by
        rw [← hbExt_lt ⟨t.1, lt_of_lt_of_le ht (Nat.le_of_lt_succ j.isLt)⟩]; exact htx⟩,
      fun ⟨i, hi, hix⟩ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩, hi,
        (hbExt_lt i).trans hix⟩⟩
  have hflag_le : ∀ i : Fin ℓ, (i : ℕ) ≤ lastGapIndex α →
      bExt.flag (α i).succ = b.flag (α i).succ := fun i hi ↦ by
    have h1 := hflag_eq ⟨(α i : ℕ) + 1, val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi⟩
    have h2 : (⟨(α i : ℕ) + 1, by
        have := val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi; omega⟩ : Fin (m + 1)) =
      (α i).succ := Fin.ext rfl
    rw [h2] at h1; exact h1.trans (hflag i hi)
  have hschub : Grassmannian.schubertSubvariety bExt α = Grassmannian.schubertSubvariety b α := by
    ext L
    rw [mem_schubertSubvariety_iff_le_lastGapIndex bExt hnc hlast,
      mem_schubertSubvariety_iff_le_lastGapIndex b hnc hlast]
    exact forall₂_congr fun i hi ↦ by rw [hflag_le i hi]
  have hplucker : Grassmannian.pluckerSchubertSubspace bExt α =
      Grassmannian.pluckerSchubertSubspace b α := by
    apply Projectivization.Subspace.submodule.symm.injective
    change (Grassmannian.pluckerSchubertSubspace bExt α).projectivization =
      (Grassmannian.pluckerSchubertSubspace b α).projectivization
    rw [← Grassmannian.projectivizationSpan_pluckerEmbedding_schubertSubvariety,
      ← Grassmannian.projectivizationSpan_pluckerEmbedding_schubertSubvariety, hschub]
  have hsc_ext :
      IsStrictlyContainedSchubert bExt α hnc (hyperplaneSubmodule bExt) (truncBasis bExt) :=
    ⟨hhyp ▸ hfinW, by rw [hhyp, hflag_le _ le_rfl]; exact hVW, fun i hi ↦ by
      rw [map_truncBasis_flag bExt
        ⟨(α i : ℕ) + 1, val_add_one_lt_pred_succ_of_le_lastGapIndex hnc hi⟩]; congr 1⟩
  have hstep_eq :
      Grassmannian.map (hyperplaneSubmodule bExt).subtype
          (hyperplaneSubmodule bExt).injective_subtype ''
          Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) =
        Grassmannian.map W.subtype W.injective_subtype ''
          Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc) := by
    rw [map_schubertSubvariety_stepPred_eq_filter_le bExt hnc hlast hsc_ext,
      map_schubertSubvariety_stepPred_eq_filter_le b hnc hlast ⟨hfinW, hVW, hflag⟩,
      hschub, hhyp]
  have hhyp_iff : ∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
      Grassmannian.IsSchubertHyperplane bExt α P ↔ Grassmannian.IsSchubertHyperplane b α P :=
    fun P ↦ by simp only [Grassmannian.isSchubertHyperplane_def, hplucker]
  have hblock_le : ∀ i ∈ Grassmannian.schubertBlockEnds α, (i : ℕ) ≤ lastGapIndex α := by
    intro i hi; rcases Grassmannian.mem_schubertBlockEnds_iff.mp hi with ⟨hj, hgap⟩
    by_contra! hgt
    have hsucc := succ_eq_add_one_of_lastGapIndex_lt hnc hgt hj
    rw [show (⟨i.1, Nat.lt_of_succ_lt hj⟩ : Fin ℓ) = i from Fin.ext rfl] at hsucc; omega
  have hdec_iff : ∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
      Grassmannian.IsSchubertDecomposableHyperplane bExt α P ↔
        Grassmannian.IsSchubertDecomposableHyperplane b α P := fun P ↦ by
    simp only [Grassmannian.isSchubertDecomposableHyperplane_def, hhyp_iff P, hplucker,
      Grassmannian.isSchubertDecomposableElem_iff]
    refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_left fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
    rw [hflag_le i (hblock_le i hi)]
  exact ⟨bExt, hhyp, htrunc, hflag_le, hschub, hplucker, hstep_eq, hhyp_iff, hdec_iff⟩

/-- Remark `\label{salpha}` (a): if a Schubert hyperplane `P` of `Ω_α(b)` contains some
`S ∈ strictContainedFamily b α hnc`, then after changing basis to `bExt`, `Ω_α(bExt) = Ω_α(b)`,
`P` remains a Schubert hyperplane of `Ω_α(bExt)` (preserving Schubert decomposability), and `P`
contains `Ω_{α'}(ℓ, V_{m-1}, bExt')`. -/
theorem remark_salpha_part_a {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {S : Set (Grassmannian K ℓ V)} (hS : S ∈ strictContainedFamily b α hnc)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P)
    (hsub : Grassmannian.pluckerEmbedding '' S ⊆ P) :
    ∃ bExt : Module.Basis (Fin m) K V,
      Grassmannian.schubertSubvariety bExt α = Grassmannian.schubertSubvariety b α ∧
      Grassmannian.IsSchubertHyperplane bExt α P ∧
      (Grassmannian.IsSchubertDecomposableHyperplane bExt α P ↔
        Grassmannian.IsSchubertDecomposableHyperplane b α P) ∧
      S = Grassmannian.map (hyperplaneSubmodule bExt).subtype
        (hyperplaneSubmodule bExt).injective_subtype ''
          Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) ∧
      Grassmannian.pluckerEmbedding ''
        (Grassmannian.map (hyperplaneSubmodule bExt).subtype
          (hyperplaneSubmodule bExt).injective_subtype ''
            Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc)) ⊆ P := by
  rcases hS with ⟨W, b₁, hsc, rfl⟩
  obtain ⟨bExt, _, _, _, hschub, _, hstep, hhyp_iff, hdec_iff⟩ :=
    exists_extendedBasis_of_isStrictlyContainedSchubert b hnc hlast hsc
  exact ⟨bExt, hschub, (hhyp_iff P).mpr hP, hdec_iff P, hstep.symm, hstep.symm ▸ hsub⟩

/-- Remark `\label{salpha}` (b): if a Schubert hyperplane `P` of `Ω_α(b)` does not contain
`S ∈ strictContainedFamily b α hnc`, then in the extended basis `bExt`, `P` restricts to a Schubert
hyperplane `P'` of `Ω_{α'}(ℓ, V_{m-1}, bExt')` with identical hyperplane-section cardinality. -/
theorem remark_salpha_part_b {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m}
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {S : Set (Grassmannian K ℓ V)} (hS : S ∈ strictContainedFamily b α hnc)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P)
    (hnot : ¬ Grassmannian.pluckerEmbedding '' S ⊆ P) :
    ∃ (bExt : Module.Basis (Fin m) K V)
      (P' : Projectivization.Subspace K (⋀[K]^ℓ (hyperplaneSubmodule bExt))),
      Grassmannian.schubertSubvariety bExt α = Grassmannian.schubertSubvariety b α ∧
      Grassmannian.IsSchubertHyperplane (truncBasis bExt) (schubertStepPred α hnc) P' ∧
      (∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc),
        Grassmannian.pluckerEmbedding L' ∈ P' ↔
          Grassmannian.pluckerEmbedding (L'.map (hyperplaneSubmodule bExt).subtype
            (hyperplaneSubmodule bExt).injective_subtype) ∈ P) ∧
      Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P} =
        Nat.card {L' : Grassmannian K ℓ (hyperplaneSubmodule bExt) //
          L' ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) ∧
            Grassmannian.pluckerEmbedding L' ∈ P'} := by
  rcases hS with ⟨W, b₁, hsc, rfl⟩
  obtain ⟨bExt, _, _, _, hschub, _, hstep, hhyp_iff, _⟩ :=
    exists_extendedBasis_of_isStrictlyContainedSchubert b hnc hlast hsc
  rcases (Grassmannian.isSchubertHyperplane_iff_exists_dual bExt α P).mp ((hhyp_iff P).mpr hP) with
    ⟨φ, _, hP_eq⟩
  let f : ⋀[K]^ℓ (hyperplaneSubmodule bExt) →ₗ[K] ⋀[K]^ℓ V :=
    exteriorPower.map ℓ (hyperplaneSubmodule bExt).subtype
  let φ' : Module.Dual K (⋀[K]^ℓ (hyperplaneSubmodule bExt)) := φ.comp f
  let P' : Projectivization.Subspace K (⋀[K]^ℓ (hyperplaneSubmodule bExt)) :=
    Grassmannian.dualAnnihilatorHyperplane φ' ⊓
      (Grassmannian.pluckerSchubertSubspace (truncBasis bExt)
        (schubertStepPred α hnc)).projectivization
  have hmem_iff :
      ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc),
        Grassmannian.pluckerEmbedding L' ∈ P' ↔
          Grassmannian.pluckerEmbedding (L'.map (hyperplaneSubmodule bExt).subtype
            (hyperplaneSubmodule bExt).injective_subtype) ∈ P := by
    intro L' hL'
    have hL'Ω : L'.map (hyperplaneSubmodule bExt).subtype
        (hyperplaneSubmodule bExt).injective_subtype ∈ Grassmannian.schubertSubvariety bExt α := by
      rw [hschub]
      exact subset_schubertSubvariety_of_mem_strictContainedFamily b hnc hlast ⟨W, b₁, hsc, rfl⟩
        (hstep ▸ ⟨L', hL', rfl⟩)
    have hP'_sub := (Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding _ _ _).mp hL'
    have hP_sub := (Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding _ _ _).mp hL'Ω
    have hdual : Grassmannian.pluckerEmbedding L' ∈ Grassmannian.dualAnnihilatorHyperplane φ' ↔
        Grassmannian.pluckerEmbedding (L'.map (hyperplaneSubmodule bExt).subtype
          (hyperplaneSubmodule bExt).injective_subtype) ∈
          Grassmannian.dualAnnihilatorHyperplane φ := by
      rw [Grassmannian.pluckerEmbedding_map]
      generalize Grassmannian.pluckerEmbedding L' = Q
      induction Q using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, Grassmannian.mk_mem_dualAnnihilatorHyperplane_iff,
        Grassmannian.mk_mem_dualAnnihilatorHyperplane_iff]; rfl
    rw [hP_eq]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨hdual.mp h1, hP_sub⟩, fun ⟨h1, _⟩ ↦ ⟨hdual.mpr h1, hP'_sub⟩⟩
  have hnot_ker : ¬ Grassmannian.pluckerSchubertSubspace (truncBasis bExt)
      (schubertStepPred α hnc) ≤ LinearMap.ker φ' := by
    intro hle; apply hnot; rintro _ ⟨L, hLS, rfl⟩
    rw [← hstep] at hLS; rcases hLS with ⟨L', hL', rfl⟩
    have hP'_sub := (Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding _ _ _).mp hL'
    exact (hmem_iff L' hL').mp ⟨by
      rw [Grassmannian.dualAnnihilatorHyperplane_def]
      exact Projectivization.Subspace.submodule.symm.monotone hle hP'_sub, hP'_sub⟩
  have hP'_hyp := Grassmannian.isSchubertHyperplane_dualAnnihilatorHyperplane_inf
    (truncBasis bExt) (schubertStepPred α hnc) φ' hnot_ker
  have hcard :
      Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.map W.subtype W.injective_subtype ''
            Grassmannian.schubertSubvariety b₁ (schubertStepPred α hnc) ∧
          Grassmannian.pluckerEmbedding L ∈ P} =
      Nat.card {L' : Grassmannian K ℓ (hyperplaneSubmodule bExt) //
        L' ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) ∧
          Grassmannian.pluckerEmbedding L' ∈ P'} := by
    rw [← hstep]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun p : {L' : Grassmannian K ℓ (hyperplaneSubmodule bExt) //
          L' ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) ∧
            Grassmannian.pluckerEmbedding L' ∈ P'} ↦
        (⟨p.1.map (hyperplaneSubmodule bExt).subtype (hyperplaneSubmodule bExt).injective_subtype,
          ⟨p.1, p.2.1, rfl⟩, (hmem_iff p.1 p.2.1).mp p.2.2⟩ :
          {L : Grassmannian K ℓ V //
            L ∈ Grassmannian.map (hyperplaneSubmodule bExt).subtype
                (hyperplaneSubmodule bExt).injective_subtype ''
                Grassmannian.schubertSubvariety (truncBasis bExt) (schubertStepPred α hnc) ∧
              Grassmannian.pluckerEmbedding L ∈ P}))
      ⟨fun _ _ h ↦ Subtype.ext (Grassmannian.map_injective _
          (hyperplaneSubmodule bExt).injective_subtype (congr_arg Subtype.val h)),
        fun ⟨_, ⟨L', hL', rfl⟩, hLP⟩ ↦ ⟨⟨L', hL', (hmem_iff L' hL').mpr hLP⟩, rfl⟩⟩)).symm
  exact ⟨bExt, P', hschub, hP'_hyp, hmem_iff, hcard⟩

end RemarkSalpha

/-! ### 3. Proposition `\label{prop1}`: Cardinality of `𝔖_α` and Fibers -/

section Proposition1

/-- Bijection between `strictContainedFamily b α hnc` and `(m - 1)`-dimensional subspaces of `V`
containing `V_{α_k}`. -/
noncomputable def strictContainedFamilyEquivHyperplanes {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    {W : Submodule K V //
      b.flag (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩).succ ≤ W ∧
      Module.finrank K W = m - 1} ≃ strictContainedFamily b α hnc :=
  Equiv.ofBijective
    (fun W ↦ ⟨{L ∈ Grassmannian.schubertSubvariety b α | L.submodule ≤ W.1},
      (mem_strictContainedFamily_iff_exists_hyperplane b hnc hlast).mpr
        ⟨W.1, W.2.1, W.2.2, rfl⟩⟩)
    ⟨fun W₁ W₂ h ↦ Subtype.ext (hyperplane_eq_of_filter_le_eq b hnc hlast W₁.2.1 W₂.2.1
        W₁.2.2 W₂.2.2 (congr_arg Subtype.val h)),
      fun ⟨_, hS⟩ ↦ by
        rcases (mem_strictContainedFamily_iff_exists_hyperplane b hnc hlast).mp hS with
          ⟨W, hVW, hfinW, rfl⟩
        exact ⟨⟨W, hVW, hfinW⟩, rfl⟩⟩

/-- Proposition `\label{prop1}` (`qBinom` form of `\label{eq}`):
`|𝔖_α(ℓ, V_m, B)| = qBinom q (m - (α_k + 1)) 1`. -/
theorem natCard_strictContainedFamily_eq_qBinom [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Nat.card (strictContainedFamily b α hnc) =
      qBinom (Fintype.card K)
        (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1))
        1 := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hk₀ := Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)
  have hℓ := two_le_of_not_isConsecutive hnc; have hℓm := lt_of_not_isConsecutive hnc
  have hfinV : Module.finrank K V = m :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hfinF : Module.finrank K (b.flag (α ⟨lastGapIndex α, hk₀⟩).succ) =
      (α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1 := b.finrank_flag _
  have hle : Module.finrank K (b.flag (α ⟨lastGapIndex α, hk₀⟩).succ) ≤ m - 1 :=
    hfinF ▸ Nat.le_of_lt_succ (val_add_one_lt_pred_succ_of_le_lastGapIndex hnc le_rfl)
  rw [← Nat.card_congr (strictContainedFamilyEquivHyperplanes b hnc hlast),
    natCard_hyperplanes_containing (by omega) hfinV _ hle, hfinF]

/-- Proposition `\label{prop1}` (multiplication form of `\label{eq}`):
`|𝔖_α(ℓ, V_m, B)| * (q - 1) = q^{m - (α_k + 1)} - 1`. -/
theorem natCard_strictContainedFamily_mul_sub_one [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Nat.card (strictContainedFamily b α hnc) * (Fintype.card K - 1) =
      Fintype.card K ^
        (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1 := by
  rw [natCard_strictContainedFamily_eq_qBinom b hnc hlast, qBinom_one_right_mul_sub_one]

/-- Proposition `\label{prop1}`, Eq `\label{eq}` (in `ℕ`):
`|𝔖_α(ℓ, V_m, B)| = (q^{m - (α_k + 1)} - 1) / (q - 1)`. -/
theorem natCard_strictContainedFamily [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Nat.card (strictContainedFamily b α hnc) =
      (Fintype.card K ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1) / (Fintype.card K - 1) := by
  rw [natCard_strictContainedFamily_eq_qBinom b hnc hlast,
    qBinom_one_right_eq_div Fintype.one_lt_card]

/-- Proposition `\label{prop1}`, Eq `\label{eq}` (in `ℝ`). -/
theorem natCard_strictContainedFamily_real [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    (Nat.card (strictContainedFamily b α hnc) : ℝ) =
      ((Fintype.card K : ℝ) ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1) / ((Fintype.card K : ℝ) - 1) := by
  have hsub_pos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 :=
    sub_pos.mpr (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  rw [eq_div_iff hsub_pos.ne']
  have hnat := natCard_strictContainedFamily_mul_sub_one b hnc hlast
  have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card K ^
      (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hcast : ((Nat.card (strictContainedFamily b α hnc) * (Fintype.card K - 1) : ℕ) : ℝ) =
      ((Fintype.card K ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1 : ℕ) : ℝ) := by rw [hnat]
  push_cast [h1, h2] at hcast; exact hcast

/-- Proposition `\label{prop1}` (`qBinom` form of `\label{ineq}`): every `L ∈ Ω_α(b)` lies in at
least `qBinom q ((m - (α_k + 1)) - (ℓ - (k + 1))) 1` members of `strictContainedFamily b α hnc`. -/
theorem qBinom_le_natCard_strictContainedFamily_mem [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {L : Grassmannian K ℓ V} (hL : L ∈ Grassmannian.schubertSubvariety b α) :
    qBinom (Fintype.card K)
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) 1 ≤
      Nat.card {S : strictContainedFamily b α hnc // L ∈ S.1} := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hk₁ := lastGapIndex_add_one_lt hnc; have hk₀ := Nat.lt_of_succ_lt hk₁
  have hℓ := two_le_of_not_isConsecutive hnc; have hℓm := lt_of_not_isConsecutive hnc
  set Vk : Submodule K V := b.flag (α ⟨lastGapIndex α, hk₀⟩).succ
  have hfinV : Module.finrank K V = m :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hfinVk : Module.finrank K Vk = (α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1 := b.finrank_flag _
  have hinf : lastGapIndex α + 1 ≤ Module.finrank K ↥(L.submodule ⊓ Vk) :=
    (Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag b α L).mp hL ⟨lastGapIndex α, hk₀⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.submodule Vk
  rw [L.finrank_submodule, hfinVk] at hadd
  have hgap := gap_at_lastGapIndex hnc; have hsubgap := sub_gap_eq_of_last_eq hnc hlast
  have hfinU_pred : Module.finrank K ↥(L.submodule ⊔ Vk) ≤ m - 1 := by omega
  let e := strictContainedFamilyEquivHyperplanes b hnc hlast
  have heq : {W : Submodule K V // L.submodule ⊔ Vk ≤ W ∧ Module.finrank K W = m - 1} ≃
      {S : strictContainedFamily b α hnc // L ∈ S.1} :=
    { toFun := fun W ↦
        ⟨e ⟨W.1, le_trans le_sup_right W.2.1, W.2.2⟩, ⟨hL, le_trans le_sup_left W.2.1⟩⟩
      invFun := fun S ↦
        ⟨(e.symm S.1).1, sup_le (by
            have hSmem : L ∈ (e (e.symm S.1)).1 := by rw [e.apply_symm_apply]; exact S.2
            exact hSmem.2) (e.symm S.1).2.1, (e.symm S.1).2.2⟩
      left_inv := fun W ↦ Subtype.ext (by
        dsimp only
        exact congr_arg Subtype.val
          (e.symm_apply_apply ⟨W.1, le_trans le_sup_right W.2.1, W.2.2⟩))
      right_inv := fun S ↦ Subtype.ext (e.apply_symm_apply S.1) }
  rw [← Nat.card_congr heq, natCard_hyperplanes_containing (by omega) hfinV _ hfinU_pred]
  exact qBinom_one_right_mono (by omega)

/-- Proposition `\label{prop1}`, Eq `\label{ineq}` (in `ℕ`): for every `L ∈ Ω_α(b)`,
`(q^{(m - (α_k + 1)) - (ℓ - (k + 1))} - 1) / (q - 1) ≤ |{S ∈ 𝔖_α | L ∈ S}|`. -/
theorem natCard_strictContainedFamily_mem_ge [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {L : Grassmannian K ℓ V} (hL : L ∈ Grassmannian.schubertSubvariety b α) :
    (Fintype.card K ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1) / (Fintype.card K - 1) ≤
      Nat.card {S : strictContainedFamily b α hnc // L ∈ S.1} := by
  rw [← qBinom_one_right_eq_div Fintype.one_lt_card]
  exact qBinom_le_natCard_strictContainedFamily_mem b hnc hlast hL

/-- Proposition `\label{prop1}`, Eq `\label{ineq}` (in `ℝ`). -/
theorem natCard_strictContainedFamily_mem_ge_real [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {L : Grassmannian K ℓ V} (hL : L ∈ Grassmannian.schubertSubvariety b α) :
    ((Fintype.card K : ℝ) ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1) / ((Fintype.card K : ℝ) - 1) ≤
      (Nat.card {S : strictContainedFamily b α hnc // L ∈ S.1} : ℝ) := by
  have hsub_pos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 :=
    sub_pos.mpr (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  rw [div_le_iff₀ hsub_pos]
  have hnat := Nat.mul_le_mul_right (Fintype.card K - 1)
    (qBinom_le_natCard_strictContainedFamily_mem b hnc hlast hL)
  rw [qBinom_one_right_mul_sub_one] at hnat
  have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card K ^
      ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        (ℓ - (lastGapIndex α + 1))) := Nat.one_le_pow _ _ Fintype.card_pos
  have hcast : ((Fintype.card K ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1 : ℕ) : ℝ) ≤
      ((Nat.card {S : strictContainedFamily b α hnc // L ∈ S.1} * (Fintype.card K - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast [h1, h2] at hcast; exact hcast

end Proposition1

/-! ### 4. Lemma `\label{dc}`: Double Counting Bound -/

section DoubleCounting

/-- The maximum `M_α = max { |P ∩ S| : S ∈ 𝔖_α(ℓ, V_m, B) }` from Lemma `\label{dc}`. -/
noncomputable def maxStrictContainedSection {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) : ℕ :=
  sSup ((fun S ↦
      Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P}) ''
    strictContainedFamily b α hnc)

/-- Definitional unfolding of `maxStrictContainedSection`. -/
theorem maxStrictContainedSection_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    maxStrictContainedSection b α hnc P =
      sSup ((fun S ↦
          Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P}) ''
        strictContainedFamily b α hnc) := by rfl

/-- Every `S ∈ 𝔖_α(ℓ, V_m, B)` satisfies `|P ∩ S| ≤ maxStrictContainedSection b α hnc P`. -/
theorem le_maxStrictContainedSection [Finite K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) (P : Projectivization.Subspace K (⋀[K]^ℓ V))
    {S : Set (Grassmannian K ℓ V)} (hS : S ∈ strictContainedFamily b α hnc) :
    Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      maxStrictContainedSection b α hnc P := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  exact le_csSup ((Set.toFinite _).image _).bddAbove ⟨S, hS, rfl⟩

/-- If every `S ∈ 𝔖_α(ℓ, V_m, B)` satisfies `|P ∩ S| ≤ M`, then
`maxStrictContainedSection b α hnc P ≤ M`. -/
theorem maxStrictContainedSection_le {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α) (P : Projectivization.Subspace K (⋀[K]^ℓ V))
    {M : ℕ} (hM : ∀ S ∈ strictContainedFamily b α hnc,
      Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤ M) :
    maxStrictContainedSection b α hnc P ≤ M :=
  csSup_le' fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hM S hS

/-- Lemma `\label{dc}` (multiplication form in `ℕ`): for any subspace `P` and upper bound `M` on
all sections `|P ∩ S|` (`S ∈ 𝔖_α`),
`|P ∩ Ω_α| * (q^{(m - (α_k + 1)) - (ℓ - (k + 1))} - 1) ≤ (q^{m - (α_k + 1)} - 1) * M`. -/
theorem doubleCounting_mul_le [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) {M : ℕ}
    (hM : ∀ S ∈ strictContainedFamily b α hnc,
      Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤ M) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} *
      (Fintype.card K ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1) ≤
      (Fintype.card K ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1) * M := by
  classical
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let A := {L : Grassmannian K ℓ V //
    L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P}
  let B := strictContainedFamily b α hnc
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  set e₁ := (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
    (ℓ - (lastGapIndex α + 1))
  set e₂ := m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)
  have hlow : Nat.card A * qBinom (Fintype.card K) e₁ 1 ≤
      ∑ a : A, ∑ s : B, (if a.1 ∈ s.1 then (1 : ℕ) else 0) := by
    rw [Nat.card_eq_fintype_card (α := A), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := {s : B // a.1 ∈ s.1})]
    exact qBinom_le_natCard_strictContainedFamily_mem b hnc hlast a.2.1
  have hup : (∑ s : B, ∑ a : A, (if a.1 ∈ s.1 then (1 : ℕ) else 0)) ≤
      qBinom (Fintype.card K) e₂ 1 * M := by
    calc (∑ s : B, ∑ a : A, (if a.1 ∈ s.1 then (1 : ℕ) else 0))
        ≤ ∑ _s : B, M := Finset.sum_le_sum fun s _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := {a : A // a.1 ∈ s.1})]
          have heq : {a : A // a.1 ∈ s.1} ≃
              {L : Grassmannian K ℓ V // L ∈ s.1 ∧ Grassmannian.pluckerEmbedding L ∈ P} :=
            { toFun := fun ⟨⟨L, _, hLP⟩, hLs⟩ ↦ ⟨L, hLs, hLP⟩
              invFun := fun ⟨L, hLs, hLP⟩ ↦
                ⟨⟨L, subset_schubertSubvariety_of_mem_strictContainedFamily b hnc hlast s.2 hLs,
                  hLP⟩, hLs⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr heq]; exact hM s.1 s.2
      _ = qBinom (Fintype.card K) e₂ 1 * M := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card (α := B),
            natCard_strictContainedFamily_eq_qBinom b hnc hlast]
  have hmid : Nat.card A * qBinom (Fintype.card K) e₁ 1 ≤ qBinom (Fintype.card K) e₂ 1 * M :=
    le_trans hlow (by rw [Finset.sum_comm]; exact hup)
  have hmul := Nat.mul_le_mul_right (Fintype.card K - 1) hmid
  calc Nat.card A * (Fintype.card K ^ e₁ - 1)
      = Nat.card A * qBinom (Fintype.card K) e₁ 1 * (Fintype.card K - 1) := by
        rw [mul_assoc, qBinom_one_right_mul_sub_one]
    _ ≤ qBinom (Fintype.card K) e₂ 1 * M * (Fintype.card K - 1) := hmul
    _ = (Fintype.card K ^ e₂ - 1) * M := by rw [mul_right_comm, qBinom_one_right_mul_sub_one]

/-- Lemma `\label{dc}` (division form in `ℝ`, exact match to L951):
`|P ∩ Ω_α| ≤ ((q^{m - (α_k + 1)} - 1) / (q^{(m - (α_k + 1)) - (ℓ - (k + 1))} - 1)) * M`. -/
theorem doubleCounting_real_le [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) {M : ℕ}
    (hM : ∀ S ∈ strictContainedFamily b α hnc,
      Nat.card {L : Grassmannian K ℓ V // L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤ M) :
    (Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} : ℝ) ≤
      (((Fintype.card K : ℝ) ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          1) /
        ((Fintype.card K : ℝ) ^
          ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
            (ℓ - (lastGapIndex α + 1))) - 1)) * (M : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card K := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hgap := gap_at_lastGapIndex hnc; have hsub := sub_gap_eq_of_last_eq hnc hlast
  set e₁ := (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
    (ℓ - (lastGapIndex α + 1))
  set e₂ := m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)
  have hden_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ e₁ - 1 :=
    sub_pos.mpr (one_lt_pow₀ hq (by omega))
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  have hnat := doubleCounting_mul_le b hnc hlast P hM
  have h1 : 1 ≤ Fintype.card K ^ e₁ := Nat.one_le_pow _ _ Fintype.card_pos
  have h2 : 1 ≤ Fintype.card K ^ e₂ := Nat.one_le_pow _ _ Fintype.card_pos
  have hcast : ((Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} *
      (Fintype.card K ^ e₁ - 1) : ℕ) : ℝ) ≤
      (((Fintype.card K ^ e₂ - 1) * M : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast [h1, h2] at hcast; exact hcast

/-- Lemma `\label{dc}` (in `ℕ`) specialized to `M_α = maxStrictContainedSection b α hnc P`. -/
theorem doubleCounting_maxStrictContainedSection_mul_le [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} *
      (Fintype.card K ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1) ≤
      (Fintype.card K ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1) * maxStrictContainedSection b α hnc P :=
  doubleCounting_mul_le b hnc hlast P fun _ hS ↦ le_maxStrictContainedSection b hnc P hS

/-- Lemma `\label{dc}` (in `ℝ`) specialized to `M_α = maxStrictContainedSection b α hnc P`. -/
theorem doubleCounting_maxStrictContainedSection_real_le [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m} (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    (Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} : ℝ) ≤
      (((Fintype.card K : ℝ) ^
          (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          1) /
        ((Fintype.card K : ℝ) ^
          ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
            (ℓ - (lastGapIndex α + 1))) - 1)) *
        (maxStrictContainedSection b α hnc P : ℝ) :=
  doubleCounting_real_le b hnc hlast P fun _ hS ↦ le_maxStrictContainedSection b hnc P hS

end DoubleCounting

/-! ### 5. Remark `\label{trivialcases}` (II): The Case `ℓ = m - 1` -/

section TrivialCaseCodimOne

private lemma exists_unique_missing_of_succ {ℓ : ℕ} (α : Fin ℓ ↪o Fin (ℓ + 1)) :
    ∃ r : Fin (ℓ + 1), α = Fin.succAboveOrderEmb r := by
  have hcard : (Finset.univ \ Finset.univ.image α).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have himg : Finset.univ.image α = Finset.univ.erase r := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hx hxr ↦ by
        subst hxr
        exact (Finset.mem_sdiff.mp (hr.symm ▸ Finset.mem_singleton_self x)).2 hx,
      fun hne ↦ by_contra fun hnot ↦ hne (Finset.mem_singleton.mp
        (hr ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩))⟩
  have himg2 : Finset.univ.image (Fin.succAboveOrderEmb r) = Finset.univ.erase r := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      Fin.succAboveOrderEmb_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.succAbove_ne r i, fun hne ↦ Fin.exists_succAbove_eq hne⟩
  have hcard1 : (Finset.univ.erase r).card = ℓ := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega
  have heq1 : (α : Fin ℓ → Fin (ℓ + 1)) = (Finset.univ.erase r).orderEmbOfFin hcard1 :=
    Finset.orderEmbOfFin_unique hcard1
      (fun i ↦ by rw [← himg]; exact Finset.mem_image_of_mem α (Finset.mem_univ i))
      α.strictMono
  have heq2 : (Fin.succAboveOrderEmb r : Fin ℓ → Fin (ℓ + 1)) =
      (Finset.univ.erase r).orderEmbOfFin hcard1 :=
    Finset.orderEmbOfFin_unique hcard1
      (fun i ↦ by rw [← himg2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Fin.succAboveOrderEmb r).strictMono
  exact ⟨r, DFunLike.ext' (heq1.trans heq2.symm)⟩

private lemma schubertDim_succAboveOrderEmb {ℓ : ℕ} (r : Fin (ℓ + 1)) :
    Grassmannian.schubertDim (Fin.succAboveOrderEmb r) = ℓ - r.1 := by
  rw [Grassmannian.schubertDim_def]
  have hterm : ∀ i : Fin ℓ, ((Fin.succAboveOrderEmb r i : ℕ) - (i : ℕ)) =
      if r.1 ≤ (i : ℕ) then 1 else 0 := fun i ↦ by
    rw [Fin.succAboveOrderEmb_apply]
    by_cases h : i.castSucc < r
    · rw [Fin.succAbove_of_castSucc_lt r i h, Fin.val_castSucc]
      have : (i : ℕ) < r.1 := Fin.lt_def.mp h
      rw [ite_eq_right_iff.mpr (by omega)]; omega
    · rw [Fin.succAbove_of_le_castSucc r i (le_of_not_gt h), Fin.val_succ]
      have hle : r.1 ≤ (i : ℕ) := Fin.le_iff_val_le_val.mp (le_of_not_gt h)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn)]; omega
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [show (Finset.univ.filter fun i : Fin ℓ ↦ r.1 ≤ (i : ℕ)).card = (Finset.Ico r.1 ℓ).card from
    Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩),
    Nat.card_Ico]

private lemma succAboveOrderEmb_le_iff {ℓ : ℕ} (s r : Fin (ℓ + 1)) :
    Fin.succAboveOrderEmb s ≤ Fin.succAboveOrderEmb r ↔ r ≤ s := by
  constructor
  · intro h; by_contra! hlt
    have h1 := Fin.le_iff_val_le_val.mp (h ⟨s.1, by have := r.isLt; omega⟩)
    simp only [Fin.succAboveOrderEmb_apply] at h1
    rw [Fin.succAbove_of_le_castSucc s _ (Fin.le_iff_val_le_val.mpr (by simp)),
      Fin.succAbove_of_castSucc_lt r _ (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hlt))] at h1
    simp at h1
  · intro hrs i; simp only [Fin.succAboveOrderEmb_apply]
    by_cases h1 : i.castSucc < r
    · rw [Fin.succAbove_of_castSucc_lt r i h1,
        Fin.succAbove_of_castSucc_lt s i (lt_of_lt_of_le h1 hrs)]
    · rw [Fin.succAbove_of_le_castSucc r i (le_of_not_gt h1)]
      by_cases h2 : i.castSucc < s
      · rw [Fin.succAbove_of_castSucc_lt s i h2]; exact Fin.le_iff_val_le_val.mpr (by simp)
      · rw [Fin.succAbove_of_le_castSucc s i (le_of_not_gt h2)]

/-- For `α : Fin ℓ ↪o Fin (ℓ + 1)`, the ideal `Finset.Iic α` has cardinality `δ(α) + 1`. -/
theorem card_Iic_of_succ {ℓ : ℕ} (α : Fin ℓ ↪o Fin (ℓ + 1)) :
    (Finset.Iic α).card = Grassmannian.schubertDim α + 1 := by
  obtain ⟨r, rfl⟩ := exists_unique_missing_of_succ α
  rw [schubertDim_succAboveOrderEmb]
  have hcard : (Finset.Iic (Fin.succAboveOrderEmb r)).card = (Finset.Ici r).card :=
    Finset.card_bij
      (fun β _ ↦ (exists_unique_missing_of_succ β).choose)
      (fun β hβ ↦ by
        rw [Finset.mem_Iic, (exists_unique_missing_of_succ β).choose_spec,
          succAboveOrderEmb_le_iff] at hβ
        exact Finset.mem_Ici.mpr hβ)
      (fun β₁ _ β₂ _ h ↦ by
        rw [(exists_unique_missing_of_succ β₁).choose_spec,
          (exists_unique_missing_of_succ β₂).choose_spec, h])
      (fun s hs ↦ ⟨Fin.succAboveOrderEmb s,
        Finset.mem_Iic.mpr ((succAboveOrderEmb_le_iff s r).mpr (Finset.mem_Ici.mp hs)), by
        have hspec := (exists_unique_missing_of_succ (Fin.succAboveOrderEmb s)).choose_spec
        exact le_antisymm ((succAboveOrderEmb_le_iff _ _).mp hspec.le)
          ((succAboveOrderEmb_le_iff _ _).mp hspec.ge)⟩)
  rw [hcard, Fin.card_Ici]; have := r.isLt; omega

/-- Remark `\label{trivialcases}` (II): for `m = ℓ + 1`,
`|Ω_α(b)| = ∑_{j = 0}^{δ(α)} q^j`. -/
theorem natCard_schubertSubvariety_of_succ [Fintype K] {ℓ m : ℕ} (hm : m = ℓ + 1)
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Nat.card (Grassmannian.schubertSubvariety b α) =
      ∑ j ∈ Finset.range (Grassmannian.schubertDim α + 1), Fintype.card K ^ j := by
  subst hm; obtain ⟨r, rfl⟩ := exists_unique_missing_of_succ α
  rw [Grassmannian.natCard_schubertSubvariety, schubertDim_succAboveOrderEmb]
  refine Finset.sum_bij (fun β _ ↦ Grassmannian.schubertDim β)
    (fun β hβ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Grassmannian.schubertDim_mono (Finset.mem_Iic.mp hβ)
      rwa [schubertDim_succAboveOrderEmb] at this)))
    (fun β₁ _ β₂ _ h ↦ by
      obtain ⟨s₁, rfl⟩ := exists_unique_missing_of_succ β₁
      obtain ⟨s₂, rfl⟩ := exists_unique_missing_of_succ β₂
      rw [schubertDim_succAboveOrderEmb, schubertDim_succAboveOrderEmb] at h
      have := s₁.isLt; have := s₂.isLt; rw [show s₁ = s₂ from Fin.ext (by omega)])
    (fun j hj ↦ by
      have hj' : j ≤ ℓ - r.1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      let s : Fin (ℓ + 1) := ⟨ℓ - j, by omega⟩
      refine ⟨Fin.succAboveOrderEmb s, Finset.mem_Iic.mpr
        ((succAboveOrderEmb_le_iff s r).mpr (Fin.le_iff_val_le_val.mpr (by dsimp [s]; omega))), ?_⟩
      rw [schubertDim_succAboveOrderEmb]; dsimp [s]; omega)
    (fun _ _ ↦ rfl)

private lemma covBy_finrank_eq_add_one {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {H W : Submodule K E} (h : H ⋖ W) :
    Module.finrank K H + 1 = Module.finrank K W := by
  have hnot : ¬ W ≤ H := fun hle ↦ (not_le_of_gt h.1) hle
  obtain ⟨x, hxW, hxH⟩ : ∃ x ∈ W, x ∉ H := by
    by_contra! hall; exact hnot fun y hy ↦ hall y hy
  have hx0 : x ≠ 0 := fun h0 ↦ hxH (h0 ▸ H.zero_mem)
  have hlt : H < H ⊔ K ∙ x := lt_of_le_of_ne le_sup_left fun heq ↦
    hxH (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hle : H ⊔ K ∙ x ≤ W := sup_le h.1.le ((Submodule.span_singleton_le_iff_mem x W).mpr hxW)
  have hsup : H ⊔ K ∙ x = W := (h.eq_or_eq hlt.le hle).resolve_left hlt.ne'
  have hinf : H ⊓ (K ∙ x) = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hyH, hyx⟩
    rcases Submodule.mem_span_singleton.mp hyx with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using H.smul_mem c⁻¹ hyH) hxH
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq H (K ∙ x)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hadd
  exact hadd.symm

private lemma natCard_projectivizationSubspace [Fintype K] {E : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (P : Projectivization.Subspace K E) :
    Nat.card P = ∑ j ∈ Finset.range (Module.finrank K P.submodule), Fintype.card K ^ j := by
  have hmem_iff : ∀ Q : Projectivization K E, Q ∈ P ↔ Q.submodule ≤ P.submodule := fun Q ↦ by
    conv_lhs => rw [← Projectivization.Subspace.submodule.symm_apply_apply P]
    exact Submodule.mem_projectivization_iff_submodule_le P.submodule Q
  have heq : P ≃ {S : Submodule K E // S ≤ P.submodule ∧ Module.finrank K S = 1} :=
    { toFun := fun Q ↦ ⟨Q.1.submodule, (hmem_iff Q.1).mp Q.2, by
        rw [Projectivization.submodule_eq]; exact finrank_span_singleton Q.1.rep_ne_zero⟩
      invFun := fun S ↦ by
        let bS := Module.finBasisOfFinrankEq K S.1 S.2.2
        have hv : (bS 0 : E) ≠ 0 := fun h0 ↦ bS.ne_zero 0 (Subtype.ext h0)
        exact ⟨Projectivization.mk K (bS 0 : E) hv,
          (Projectivization.Subspace.mem_submodule_iff P hv).mp (S.2.1 (bS 0).2)⟩
      left_inv := fun Q ↦ Subtype.ext <| by
        have hfin : Module.finrank K Q.1.submodule = 1 := by
          rw [Projectivization.submodule_eq]; exact finrank_span_singleton Q.1.rep_ne_zero
        let bS := Module.finBasisOfFinrankEq K Q.1.submodule hfin
        have hmem : (bS 0 : E) ∈ K ∙ Q.1.rep := by
          rw [← Projectivization.submodule_eq]; exact (bS 0).2
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have hc0 : c ≠ 0 := fun h0 ↦ bS.ne_zero 0 (Subtype.ext (by simp [h0] at hc; exact hc.symm))
        change Projectivization.mk K (bS 0 : E) _ = Q.1
        exact ((Projectivization.mk_eq_mk_iff K (bS 0 : E) Q.1.rep _ _).mpr
          ⟨Units.mk0 c hc0, hc⟩).trans Q.1.mk_rep
      right_inv := fun S ↦ Subtype.ext <| by
        let bS := Module.finBasisOfFinrankEq K S.1 S.2.2
        have hv : (bS 0 : E) ≠ 0 := fun h0 ↦ bS.ne_zero 0 (Subtype.ext h0)
        change (Projectivization.mk K (bS 0 : E) hv).submodule = S.1
        rw [Projectivization.submodule_mk]
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (bS 0).2)
          ((finrank_span_singleton hv).trans S.2.2.symm) }
  rw [Nat.card_congr heq, Submodule.natCard_le_and_finrank_eq, Nat.card_eq_fintype_card,
    qBinom_one_right]

/-- Remark `\label{trivialcases}` (II), part (a) (sum form): for `m = ℓ + 1` and ANY Schubert
hyperplane `P` of `Ω_α(b)`, `|P ∩ Ω_α(b)| ≤ ∑_{j = 0}^{δ(α) - 1} q^j`. -/
theorem card_schubertSection_of_succ_le_sum [Fintype K] {ℓ m : ℕ} (hm : m = ℓ + 1)
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      ∑ j ∈ Finset.range (Grassmannian.schubertDim α), Fintype.card K ^ j := by
  subst hm; have : FiniteDimensional K V := Module.Finite.of_basis b
  have : Finite (⋀[K]^ℓ V) := Finite.of_equiv _ (b.exteriorPower ℓ).equivFun.symm.toEquiv
  have : Finite (Projectivization K (⋀[K]^ℓ V)) :=
    Finite.of_surjective (fun v : {x : ⋀[K]^ℓ V // x ≠ 0} ↦ Projectivization.mk K v.1 v.2)
      fun Q ↦ ⟨⟨Q.rep, Q.rep_ne_zero⟩, Q.mk_rep⟩
  have hcov := (Grassmannian.isSchubertHyperplane_iff_covBy_submodule b α P).mp hP
  have hfin_P : Module.finrank K P.submodule = Grassmannian.schubertDim α := by
    have h1 := covBy_finrank_eq_add_one hcov
    rw [Grassmannian.finrank_pluckerSchubertSubspace, card_Iic_of_succ] at h1; omega
  have hle := Nat.card_le_card_of_injective
    (f := fun L : {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ↦
      (⟨Grassmannian.pluckerEmbedding L.1, L.2.2⟩ : P))
    fun _ _ h ↦ Subtype.ext (Grassmannian.pluckerEmbedding_injective (congr_arg Subtype.val h))
  rwa [natCard_projectivizationSubspace P, hfin_P] at hle

/-- Remark `\label{trivialcases}` (II), part (a): for `m = ℓ + 1` and ANY Schubert hyperplane `P`
of `Ω_α(b)` (over ANY finite field `K`), `|P ∩ Ω_α(b)| ≤ |Ω_α(b)| - q^{δ(α)}`. -/
theorem card_schubertSection_of_succ_le [Fintype K] {ℓ m : ℕ} (hm : m = ℓ + 1)
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α := by
  rw [natCard_schubertSubvariety_of_succ hm b α, Finset.sum_range_succ, Nat.add_sub_cancel]
  exact card_schubertSection_of_succ_le_sum hm b α hP

/-- Remark `\label{trivialcases}` (II), exact cardinality when `1 ≤ ℓ` and `m = ℓ + 1`:
via `exteriorPower.isDecomposable_of_finrank_eq_succ`, every Schubert hyperplane `P` of `Ω_α(b)`
meets `Ω_α(b)` in exact size `|Ω_α(b)| - q^{δ(α)}`. -/
theorem card_schubertSection_of_succ_eq [Fintype K] {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m = ℓ + 1)
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α := by
  subst hm; have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = ℓ + 1 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin (ℓ + 1))
  have hcov := (Grassmannian.isSchubertHyperplane_iff_covBy_submodule b α P).mp hP
  have hfin_P : Module.finrank K P.submodule = Grassmannian.schubertDim α := by
    have h1 := covBy_finrank_eq_add_one hcov
    rw [Grassmannian.finrank_pluckerSchubertSubspace, card_Iic_of_succ] at h1; omega
  have hbij : Function.Bijective (fun L : {L : Grassmannian K ℓ V //
      L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ↦
      (⟨Grassmannian.pluckerEmbedding L.1, L.2.2⟩ : P)) := by
    refine ⟨fun _ _ h ↦ Subtype.ext
        (Grassmannian.pluckerEmbedding_injective (congr_arg Subtype.val h)),
      fun ⟨Q, hQ⟩ ↦ ?_⟩
    have hdec := exteriorPower.isDecomposable_of_finrank_eq_succ hℓ hfinV Q.rep_ne_zero
    obtain ⟨w, hw_li, hw_eq⟩ := hdec.exists_linearIndependent
    let L : Grassmannian K ℓ V := ⟨Submodule.span K (Set.range w),
      ⟨FiniteDimensional.span_of_finite K (Set.finite_range w),
        (finrank_span_eq_card hw_li).trans (Fintype.card_fin ℓ)⟩⟩
    have hpl : Grassmannian.pluckerEmbedding L = Q := by
      rw [Grassmannian.pluckerEmbedding_eq_mk_of_span L hw_li rfl, ← Q.mk_rep]
      exact (Projectivization.mk_eq_mk_iff K _ Q.rep _ _).mpr ⟨1, by simp [hw_eq]⟩
    have hLΩ : L ∈ Grassmannian.schubertSubvariety b α := by
      rw [Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding, hpl]
      exact (Grassmannian.isSchubertHyperplane_def b α P ▸ hP).le hQ
    exact ⟨⟨L, hLΩ, hpl.symm ▸ hQ⟩, Subtype.ext hpl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), natCard_projectivizationSubspace P, hfin_P,
    natCard_schubertSubvariety_of_succ rfl b α, Finset.sum_range_succ, Nat.add_sub_cancel]

private lemma isDecomposable_of_ne_zero_of_eq_one {p : ℕ} (hp : p = 1) {z : ⋀[K]^p V}
    (hz : z ≠ 0) : exteriorPower.IsDecomposable z := by
  subst hp
  exact exteriorPower.isDecomposable_iff.mpr ⟨hz, fun _ ↦ exteriorPower.oneEquiv K V z,
    (exteriorPower.oneEquiv K V).injective (exteriorPower.oneEquiv_ιMulti _)⟩

/-- Remark `\label{trivialcases}` (II), part (b) (full Schubert decomposability): when `m = ℓ + 1`,
every Schubert hyperplane `P` of `Ω_α(b)` is Schubert decomposable (over ANY field `K`). -/
theorem isSchubertDecomposableHyperplane_of_isSchubertHyperplane_of_succ {ℓ m : ℕ}
    (hm : m = ℓ + 1) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Grassmannian.IsSchubertDecomposableHyperplane b α P := by
  subst hm; have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = ℓ + 1 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin (ℓ + 1))
  have hfinTop : Module.finrank K (⋀[K]^(Module.finrank K V) V) = 1 := by
    rw [Module.finrank_eq_card_basis (b.exteriorPower (Module.finrank K V)),
      ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin, hfinV, Nat.choose_self]
  let vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K :=
    (Module.finBasisOfFinrankEq K _ hfinTop).equivFun.trans (LinearEquiv.funUnique (Fin 1) K K)
  have hpℓ : (ℓ + 1 - ℓ) + ℓ = Module.finrank K V := by omega
  rcases (Grassmannian.isSchubertHyperplane_iff_exists_wedgeHyperplane b α vol hpℓ P).mp hP with
    ⟨z, ⟨L₀, hL₀, hwa⟩, hPeq⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hwa (h0 ▸ Grassmannian.wedgeAnnihilates_zero L₀)
  have hdec : exteriorPower.IsDecomposable z := isDecomposable_of_ne_zero_of_eq_one (by omega) hz0
  rw [Grassmannian.isSchubertDecomposableHyperplane_def]
  refine ⟨hP, z, (Grassmannian.isSchubertDecomposableElem_iff b α z).mpr ⟨hdec, fun i hi ↦ ?_⟩,
    by rw [hPeq, Grassmannian.wedgeHyperplane_eq_ker_wedge vol hpℓ z]⟩
  rcases Grassmannian.mem_schubertBlockEnds_iff.mp hi with ⟨hj, hgap⟩
  have hstrict : StrictMono (fun t : Fin ℓ ↦ (α t : ℕ)) :=
    fun _ _ h ↦ Fin.lt_def.mp (α.strictMono h)
  have hstep := hstrict.add_sub_le_nat (i := ⟨i.1 + 1, hj⟩) (j := ⟨ℓ - 1, by omega⟩)
    (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  have hlast_lt := (α ⟨ℓ - 1, by omega⟩).isLt
  have hval_le := Grassmannian.val_le_orderEmbedding_apply α i
  dsimp at hstep
  have hαi_eq : (α i : ℕ) = (i : ℕ) := by omega
  have hfinF : Module.finrank K (b.flag (α i).succ) = (i : ℕ) + 1 := by
    rw [b.finrank_flag]; simp [hαi_eq]
  have hinf_ge : (i : ℕ) + 1 ≤ Module.finrank K ↥(L₀.submodule ⊓ b.flag (α i).succ) :=
    (Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag b α L₀).mp hL₀ i
  have hFL₀ : b.flag (α i).succ ≤ L₀.submodule := inf_eq_right.mp <|
    Submodule.eq_of_le_of_finrank_eq inf_le_right
      (le_antisymm (Submodule.finrank_mono inf_le_right) (hfinF ▸ hinf_ge))
  have hdisj := (Grassmannian.not_wedgeAnnihilates_iff_inf_eq_bot hdec L₀).mp hwa
  have hbot : exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left _ hFL₀) (by rw [inf_comm, hdisj]))
  rw [hbot, finrank_bot, hαi_eq, Nat.sub_self]

/-- Remark `\label{trivialcases}` (II), part (b): when `m = ℓ + 1`, every Schubert hyperplane `P`
of `Ω_α(b)` is represented by a decomposable `1`-vector `z : ⋀^(m - ℓ) V`. -/
theorem exists_isDecomposable_of_isSchubertHyperplane_of_succ {ℓ m : ℕ} (hm : m = ℓ + 1)
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : Grassmannian.IsSchubertHyperplane b α P) :
    ∃ z : ⋀[K]^(m - ℓ) V, exteriorPower.IsDecomposable z ∧
      P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization := by
  rcases (Grassmannian.isSchubertDecomposableHyperplane_def b α P ▸
    isSchubertDecomposableHyperplane_of_isSchubertHyperplane_of_succ hm b α hP) with
    ⟨_, z, hz, hPeq⟩
  exact ⟨z, ((Grassmannian.isSchubertDecomposableElem_iff b α z).mp hz).1, hPeq⟩

end TrivialCaseCodimOne

end Papers.arxiv_2603_14247
