module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00677.ThresholdMultivector
public import Papers.arxiv_2603_00677.IntervalSandwich
public import Papers.arxiv_2603_00677.ExtendedBottleneck

/-!
# Morse Persistence Across Threshold Filtrations and Filtration Perturbation

Formalizes parameterized Morse birth/death events, the threshold Morse decomposition filtration,
active lifespan intervals, Morse and Conley-enriched persistence diagrams, finiteness and
critical-threshold localization, and $\varepsilon$-interleaving of multivector fields and Morse
decompositions under relation-matrix perturbations (`main.tex`,
`arXiv:2603.00677v1`, lines 1807--1979 and 2039--2172) using only standard Lean axioms:

1. Parameterized Morse birth and death (`\label{birth-death}`, lines 1859--1870):
   `IsParamMorseBirth`, `IsParamMorseDeath`, and descending-threshold `OrderDual ℝ` forms.
2. Threshold Morse filtration, active lifespan sets, right-openness, and asymptotics at
   $\pm\infty$ (lines 1810--1915): `thresholdMorsePartition`, `morseActiveSet`,
   `ordConnected_morseActiveSet`, `morseActiveSet_eq_Ico`, `not_bddAbove_morseActiveSet_iff`,
   `not_bddBelow_morseActiveSet_iff`, `morsePersistenceDiagram`, `windowedMorseDiagram`,
   `extendedMorsePoint`, and Conley-enriched diagrams.
3. Finiteness and critical-threshold localization (`\label{prop:finite-diagram}`, lines
   1916--1946): `finite_iUnion_thresholdMorsePartition_parts`,
   `csSup_morseActiveSet_mem_criticalThresholds`, `csInf_morseActiveSet_mem_criticalThresholds`.
4. Filtration stability and Morse refinement (`\label{lem:filtration_stability}`, lines
2049--2172): `filtration_stability`,
   `morse_refinement`, `morse_refinement_subset`, `morseActiveSet_sandwich`.
-/

public section

namespace Papers.arxiv_2603_00677

open AlgebraicTopology OrderDual Relation Set
open scoped Finset

/-! ### 1. Parameterized Morse birth and death -/

section ParameterizedBirthDeath
variable {Λ X : Type*} [LinearOrder Λ]
/-- Parameterized Morse birth: $M \in \mathcal{M}_\lambda$ and $\forall \mu < \lambda$,
$M \notin \mathcal{M}_\mu$. -/
def IsParamMorseBirth (𝓜 : Λ → Finset (Finset X)) (lam : Λ) (M : Finset X) : Prop :=
  M ∈ 𝓜 lam ∧ ∀ mu < lam, M ∉ 𝓜 mu
/-- Definitional unfolding of `IsParamMorseBirth`. -/
theorem isParamMorseBirth_def (𝓜 : Λ → Finset (Finset X)) (lam : Λ) (M : Finset X) :
    IsParamMorseBirth 𝓜 lam M = (M ∈ 𝓜 lam ∧ ∀ mu < lam, M ∉ 𝓜 mu) := by rfl
/-- Characterization of `IsParamMorseBirth`. -/
@[simp, grind =] theorem isParamMorseBirth_iff {𝓜 : Λ → Finset (Finset X)} {lam : Λ}
    {M : Finset X} : IsParamMorseBirth 𝓜 lam M ↔ M ∈ 𝓜 lam ∧ ∀ mu < lam, M ∉ 𝓜 mu := .rfl
/-- Parameterized Morse death: $M \notin \mathcal{M}_\lambda$ and $\exists \mu < \lambda$,
$M \in \mathcal{M}_\mu$. -/
def IsParamMorseDeath (𝓜 : Λ → Finset (Finset X)) (lam : Λ) (M : Finset X) : Prop :=
  M ∉ 𝓜 lam ∧ ∃ mu < lam, M ∈ 𝓜 mu
/-- Definitional unfolding of `IsParamMorseDeath`. -/
theorem isParamMorseDeath_def (𝓜 : Λ → Finset (Finset X)) (lam : Λ) (M : Finset X) :
    IsParamMorseDeath 𝓜 lam M = (M ∉ 𝓜 lam ∧ ∃ mu < lam, M ∈ 𝓜 mu) := by rfl
/-- Characterization of `IsParamMorseDeath`. -/
@[simp, grind =] theorem isParamMorseDeath_iff {𝓜 : Λ → Finset (Finset X)} {lam : Λ}
    {M : Finset X} : IsParamMorseDeath 𝓜 lam M ↔ M ∉ 𝓜 lam ∧ ∃ mu < lam, M ∈ 𝓜 mu := .rfl
/-- Birth and death cannot both hold at the same parameter value. -/
theorem not_isParamMorseBirth_and_isParamMorseDeath {𝓜 : Λ → Finset (Finset X)} {lam : Λ}
    {M : Finset X} : ¬ (IsParamMorseBirth 𝓜 lam M ∧ IsParamMorseDeath 𝓜 lam M) :=
  fun ⟨hb, hd⟩ ↦ hd.1 hb.1
/-- Descending real-threshold birth via `ℝᵒᵈ`: $M \in \mathcal{F}_\lambda$ and absent for
$\mu > \lambda$. -/
theorem isParamMorseBirth_orderDual_iff {𝓕 : ℝ → Finset (Finset X)} {lam : ℝ}
    {M : Finset X} : IsParamMorseBirth (fun x : ℝᵒᵈ ↦ 𝓕 (ofDual x)) (toDual lam) M ↔
      M ∈ 𝓕 lam ∧ ∀ mu : ℝ, lam < mu → M ∉ 𝓕 mu := by simp [IsParamMorseBirth, OrderDual.forall]
/-- Descending real-threshold death via `ℝᵒᵈ`: $M \notin \mathcal{F}_\lambda$ and present for
some $\mu > \lambda$. -/
theorem isParamMorseDeath_orderDual_iff {𝓕 : ℝ → Finset (Finset X)} {lam : ℝ}
    {M : Finset X} : IsParamMorseDeath (fun x : ℝᵒᵈ ↦ 𝓕 (ofDual x)) (toDual lam) M ↔
      M ∉ 𝓕 lam ∧ ∃ mu : ℝ, lam < mu ∧ M ∈ 𝓕 mu := by simp [IsParamMorseDeath, OrderDual.exists]
end ParameterizedBirthDeath

/-! ### 2. Threshold Morse filtration, active lifespan sets, and persistence diagrams -/

section ThresholdMorseFiltration
private theorem mem_parts_of_finpartition_sandwich {α : Type*} [DecidableEq α] {s : Finset α}
    {P₁ P₂ P₃ : Finpartition s} (h₃₂ : P₃ ≤ P₂) (h₂₁ : P₂ ≤ P₁) {M : Finset α}
    (hM₃ : M ∈ P₃.parts) (hM₁ : M ∈ P₁.parts) : M ∈ P₂.parts := by
  obtain ⟨x, hxM⟩ := P₃.nonempty_of_mem_parts hM₃
  obtain ⟨M₂, hM₂, hMM₂⟩ := h₃₂ hM₃; obtain ⟨M₁, hM₁', hM₂M₁⟩ := h₂₁ hM₂
  have hM₁eq : M₁ = M :=
    (P₁.part_eq_of_mem hM₁' (hM₂M₁ (hMM₂ hxM))).symm.trans (P₁.part_eq_of_mem hM₁ hxM)
  exact le_antisymm hMM₂ (hM₁eq ▸ hM₂M₁) ▸ hM₂
/-- The combinatorial Morse partition of the discrete multivector field `⊥` is `⊥`. -/
@[simp] theorem morsePartition_bot {X : Type*} [PartialOrder X] [Fintype X] [DecidableEq X] :
    morsePartition (⊥ : MultivectorField X) = ⊥ := by
  have hreach_le : ∀ {A B : {V : Finset X // V ∈ (⊥ : MultivectorField X).parts}},
      ReflTransGen (mGraph (⊥ : MultivectorField X)).Adj A B →
        ∀ {a b : X}, a ∈ A.1 → b ∈ B.1 → b ≤ a := by
    intro A B hAB; induction hAB with
    | refl =>
      intro a b ha hb; obtain ⟨z, -, hz⟩ := Finpartition.mem_bot_iff.mp A.2
      have haz : a = z := Finset.mem_singleton.mp (hz ▸ ha)
      have hbz : b = z := Finset.mem_singleton.mp (hz ▸ hb); rw [haz, hbz]
    | @tail C D _ hCD ih =>
      intro a b ha hb; obtain ⟨_, -, hd⟩ := Finpartition.mem_bot_iff.mp D.2
      obtain ⟨z, hzD, hzcl⟩ := mGraph_adj_iff.mp hCD
      obtain ⟨w, hwC, hzw⟩ := mem_posetClosure_iff.mp hzcl
      have hbz : b = z := (Finset.mem_singleton.mp (hd ▸ hb)).trans
        (Finset.mem_singleton.mp (hd ▸ hzD)).symm
      exact (hbz ▸ hzw).trans (ih ha hwC)
  refine le_bot_iff.mp fun M hM ↦ ?_
  obtain ⟨x, hxM⟩ := (morsePartition (⊥ : MultivectorField X)).nonempty_of_mem_parts hM
  refine ⟨{x}, Finpartition.mem_bot_iff.mpr ⟨x, Finset.mem_univ x, rfl⟩, fun y hyM ↦ ?_⟩
  have hpart : y ∈ (morsePartition (⊥ : MultivectorField X)).part x :=
    ((morsePartition (⊥ : MultivectorField X)).part_eq_of_mem hM hxM).symm ▸ hyM
  obtain ⟨hxy, hyx⟩ := Digraph.toSCC_eq_iff.mp (mem_part_morsePartition_iff.mp hpart)
  have hx0 : x ∈ (multivectorSubtype (⊥ : MultivectorField X) x).1 :=
    coe_multivectorSubtype (⊥ : MultivectorField X) x ▸ mem_multivectorOf_self _ x
  have hy0 : y ∈ (multivectorSubtype (⊥ : MultivectorField X) y).1 :=
    coe_multivectorSubtype (⊥ : MultivectorField X) y ▸ mem_multivectorOf_self _ y
  exact Finset.mem_singleton.mpr (le_antisymm (hreach_le hxy hx0 hy0) (hreach_le hyx hy0 hx0))
/-- The combinatorial Morse partition of the whole-space multivector field `⊤` is `⊤`. -/
@[simp] theorem morsePartition_top {X : Type*} [PartialOrder X] [Fintype X] [DecidableEq X] :
    morsePartition (⊤ : MultivectorField X) = ⊤ :=
  top_le_iff.mp (MultivectorField.toFinpartition_top (X := X) ▸ le_morsePartition ⊤)

/-- Incidence poset `GraphPoset (upperTriangularDigraph V)` of the upper-triangular digraph. -/
abbrev UpperGraphPoset (V : Type*) [Preorder V] : Type _ :=
  GraphPoset (upperTriangularDigraph V)
/-- Subsets $M \subseteq X_G$ whose $k$-th Conley Betti number over `K` equals `β`. -/
abbrev ConleyMorseSubset (K : Type*) [Field K] (V : Type*) [Preorder V] (k β : ℕ) : Type _ :=
  {M : Finset (UpperGraphPoset V) // conleyBetti K (↑M : Set (UpperGraphPoset V)) k = β}

variable {V : Type*} [Fintype V] [LinearOrder V]
/-- `Fintype` instance on `ConleyMorseSubset K V k β`. -/
noncomputable instance instFintypeConleyMorseSubset (K : Type*) [Field K] (k β : ℕ) :
    Fintype (ConleyMorseSubset K V k β) := Fintype.ofFinite _
/-- Combinatorial Morse decomposition $\mathcal{M}_W(\lambda)$ of `thresholdMultivectorField`. -/
noncomputable def thresholdMorsePartition (W : Matrix V V ℝ) (lam : ℝ) :
    Finpartition (Finset.univ : Finset (UpperGraphPoset V)) :=
  morsePartition (thresholdMultivectorField W lam)
/-- Definitional unfolding of `thresholdMorsePartition`. -/
theorem thresholdMorsePartition_def (W : Matrix V V ℝ) (lam : ℝ) :
    thresholdMorsePartition W lam = morsePartition (thresholdMultivectorField W lam) := by rfl
/-- Decreasing the threshold coarsens `thresholdMorsePartition W`. -/
theorem thresholdMorsePartition_le_of_le (W : Matrix V V ℝ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    thresholdMorsePartition W lam₂ ≤ thresholdMorsePartition W lam₁ :=
  thresholdMorsePartition_anti W h
/-- Active lifespan set $\{\lambda \in \mathbb{R} \mid M \in \mathcal{M}_W(\lambda)\}$. -/
def morseActiveSet (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) : Set ℝ :=
  {lam : ℝ | M ∈ (thresholdMorsePartition W lam).parts}
/-- Definitional unfolding of `morseActiveSet`. -/
theorem morseActiveSet_def (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    morseActiveSet W M = {lam : ℝ | M ∈ (thresholdMorsePartition W lam).parts} := by rfl
/-- Membership characterization for `morseActiveSet W M`. -/
@[simp, grind =] theorem mem_morseActiveSet_iff {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} {lam : ℝ} :
    lam ∈ morseActiveSet W M ↔ M ∈ (thresholdMorsePartition W lam).parts := .rfl
/-- Every active lifespan set `morseActiveSet W M` is order-convex (`OrdConnected`) in `ℝ`. -/
theorem ordConnected_morseActiveSet (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    (morseActiveSet W M).OrdConnected :=
  ⟨fun _ hx _ hz _ ⟨hxy, hyz⟩ ↦ mem_parts_of_finpartition_sandwich
    (thresholdMorsePartition_le_of_le W hyz) (thresholdMorsePartition_le_of_le W hxy) hz hx⟩
/-- Right-constancy of `thresholdMultivectorField W` on `[lam, lam + δ)` for some `δ > 0`. -/
theorem exists_Ico_thresholdMultivectorField_eq (W : Matrix V V ℝ) (lam : ℝ) :
    ∃ δ > 0, ∀ mu ∈ Set.Ico lam (lam + δ),
      thresholdMultivectorField W mu = thresholdMultivectorField W lam := by
  classical
  let S := (criticalThresholds W).filter (lam < ·)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS - lam, sub_pos.mpr (Finset.mem_filter.mp (S.min'_mem hS)).2,
      fun mu hmu ↦ (thresholdMultivectorField_eq_of_no_critical_in_Ioc hmu.1 ?_).symm⟩
    intro c hc ⟨hlamc, hcmu⟩
    linarith [Finset.min'_le S c (Finset.mem_filter.mpr ⟨hc, hlamc⟩), hmu.2]
  · refine ⟨1, zero_lt_one, fun mu hmu ↦
      (thresholdMultivectorField_eq_of_no_critical_in_Ioc hmu.1 ?_).symm⟩
    exact fun c hc ⟨hlamc, _⟩ ↦ hS ⟨c, Finset.mem_filter.mpr ⟨hc, hlamc⟩⟩
/-- Right-openness of `morseActiveSet W M`: `Set.Ico lam (lam + δ) ⊆ morseActiveSet W M`. -/
theorem exists_Ico_subset_morseActiveSet {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    {lam : ℝ} (hlam : lam ∈ morseActiveSet W M) :
    ∃ δ > 0, Set.Ico lam (lam + δ) ⊆ morseActiveSet W M := by
  obtain ⟨δ, hδ, heq⟩ := exists_Ico_thresholdMultivectorField_eq W lam
  refine ⟨δ, hδ, fun mu hmu ↦ ?_⟩
  rw [mem_morseActiveSet_iff, thresholdMorsePartition_def, heq mu hmu]; exact hlam
/-- Every nonempty bounded `morseActiveSet W M` satisfies `sInf < sSup`. -/
theorem csInf_lt_csSup_morseActiveSet {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hne : (morseActiveSet W M).Nonempty) (hbL : BddBelow (morseActiveSet W M))
    (hbU : BddAbove (morseActiveSet W M)) :
    sInf (morseActiveSet W M) < sSup (morseActiveSet W M) := by
  obtain ⟨lam, hlam⟩ := hne; obtain ⟨δ, hδ, hsub⟩ := exists_Ico_subset_morseActiveSet hlam
  have hmid : lam + δ / 2 ∈ morseActiveSet W M := hsub ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt (csInf_le hbL hlam) (lt_of_lt_of_le (by linarith) (le_csSup hbU hmid))
/-- Every nonempty bounded-below `morseActiveSet W M` contains its lower endpoint `sInf`. -/
theorem csInf_mem_morseActiveSet {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hne : (morseActiveSet W M).Nonempty) (hbL : BddBelow (morseActiveSet W M)) :
    sInf (morseActiveSet W M) ∈ morseActiveSet W M := by
  set d := sInf (morseActiveSet W M)
  obtain ⟨δ, hδ, heq⟩ := exists_Ico_thresholdMultivectorField_eq W d
  obtain ⟨mu, hmuS, hmu_lt⟩ := (csInf_lt_iff hbL hne).mp (lt_add_of_pos_right d hδ)
  rw [mem_morseActiveSet_iff, thresholdMorsePartition_def, ← heq mu ⟨csInf_le hbL hmuS, hmu_lt⟩]
  exact hmuS
/-- No bounded-above `morseActiveSet W M` contains its upper endpoint `sSup`. -/
theorem csSup_notMem_morseActiveSet {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hbU : BddAbove (morseActiveSet W M)) : sSup (morseActiveSet W M) ∉ morseActiveSet W M := by
  intro hb; obtain ⟨δ, hδ, hsub⟩ := exists_Ico_subset_morseActiveSet hb
  linarith [le_csSup hbU (hsub ⟨by linarith, by linarith⟩ :
    sSup (morseActiveSet W M) + δ / 2 ∈ morseActiveSet W M)]
/-- Every nonempty bounded `morseActiveSet W M` equals `Set.Ico (sInf ...) (sSup ...)`. -/
theorem morseActiveSet_eq_Ico {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hne : (morseActiveSet W M).Nonempty) (hbL : BddBelow (morseActiveSet W M))
    (hbU : BddAbove (morseActiveSet W M)) :
    morseActiveSet W M = Set.Ico (sInf (morseActiveSet W M)) (sSup (morseActiveSet W M)) := by
  ext x; refine ⟨fun hx ↦ ⟨csInf_le hbL hx, lt_of_le_of_ne (le_csSup hbU hx)
    fun heq ↦ csSup_notMem_morseActiveSet hbU (heq ▸ hx)⟩, fun ⟨hL, hU⟩ ↦ ?_⟩
  obtain ⟨y, hyS, hxy⟩ := (lt_csSup_iff hbU hne).mp hU
  exact (ordConnected_morseActiveSet W M).out (csInf_mem_morseActiveSet hne hbL) hyS ⟨hL, hxy.le⟩
/-- On any nonempty bounded `morseActiveSet W M`, `intervalPoint` lies off `Set.diagonal ℝ`. -/
theorem intervalPoint_morseActiveSet_notMem_diagonal (d₀ : ℝ) {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (hne : (morseActiveSet W M).Nonempty)
    (hbL : BddBelow (morseActiveSet W M)) (hbU : BddAbove (morseActiveSet W M)) :
    intervalPoint d₀ (morseActiveSet W M) ∉ Set.diagonal ℝ := by
  rw [intervalPoint_of_nonempty hne, Set.mem_diagonal_iff]
  exact (csInf_lt_csSup_morseActiveSet hne hbL hbU).ne'

private theorem exists_forall_thresholdMorsePartition_eq_bot (W : Matrix V V ℝ) :
    ∃ U : ℝ, ∀ lam : ℝ, U ≤ lam → thresholdMorsePartition W lam = ⊥ := by
  classical
  have hmk (U : ℝ) (hU : ∀ c ∈ criticalThresholds W, c ≤ U) (lam : ℝ) (hlam : U ≤ lam) :
      thresholdMorsePartition W lam = ⊥ := by
    have hbot : thresholdMultivectorField W lam = ⊥ :=
      singletonGraphMultivectorField_def (upperTriangularDigraph V) ▸
        thresholdMultivectorField_eq_singleton_of_forall_le fun i j hij ↦
          (hU _ (mem_criticalThresholds_iff.mpr ⟨i, j, hij, rfl⟩)).trans hlam
    rw [thresholdMorsePartition_def, hbot, morsePartition_bot]
  by_cases hne : (criticalThresholds W).Nonempty
  · exact ⟨(criticalThresholds W).max' hne, hmk _ fun _ hc ↦ (criticalThresholds W).le_max' _ hc⟩
  · exact ⟨0, hmk 0 fun c hc ↦ (hne ⟨c, hc⟩).elim⟩
private theorem exists_forall_thresholdMorsePartition_eq_top (W : Matrix V V ℝ) :
    ∃ L : ℝ, ∀ lam : ℝ, lam ≤ L → thresholdMorsePartition W lam = ⊤ := by
  classical
  have hmk (L : ℝ) (hL : ∀ c ∈ criticalThresholds W, L < c) (lam : ℝ) (hlam : lam ≤ L) :
      thresholdMorsePartition W lam = ⊤ := by
    have htop : thresholdMultivectorField W lam = ⊤ :=
      wholeSpaceGraphMultivectorField_def (upperTriangularDigraph V) ▸
        thresholdMultivectorField_eq_wholeSpace_of_forall_lt fun i j hij ↦
          lt_of_le_of_lt hlam (hL _ (mem_criticalThresholds_iff.mpr ⟨i, j, hij, rfl⟩))
    rw [thresholdMorsePartition_def, htop, morsePartition_top]
  by_cases hne : (criticalThresholds W).Nonempty
  · exact ⟨(criticalThresholds W).min' hne - 1, hmk _ fun c hc ↦
      by linarith [(criticalThresholds W).min'_le c hc]⟩
  · exact ⟨0, hmk 0 fun c hc ↦ (hne ⟨c, hc⟩).elim⟩
/-- Asymptotics at $+\infty$: `¬ BddAbove (morseActiveSet W M)` iff `M` is a singleton `{x}`. -/
theorem not_bddAbove_morseActiveSet_iff (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    ¬ BddAbove (morseActiveSet W M) ↔ ∃ x : UpperGraphPoset V, M = {x} := by
  obtain ⟨U, hU⟩ := exists_forall_thresholdMorsePartition_eq_bot W
  rw [not_bddAbove_iff]; refine ⟨fun hunb ↦ ?_, fun ⟨x, hx⟩ a ↦ ?_⟩
  · obtain ⟨lam, hlamS, hUlam⟩ := hunb U
    rw [mem_morseActiveSet_iff, hU lam hUlam.le, Finpartition.mem_bot_iff] at hlamS
    obtain ⟨x, -, rfl⟩ := hlamS; exact ⟨x, rfl⟩
  · refine ⟨max U (a + 1), ?_, by linarith [le_max_right U (a + 1)]⟩
    rw [mem_morseActiveSet_iff, hU _ (le_max_left _ _), Finpartition.mem_bot_iff]
    exact ⟨x, Finset.mem_univ x, hx.symm⟩
/-- Asymptotics at $-\infty$ via `⊤`: `¬ BddBelow (morseActiveSet W M)` iff `M ∈ (⊤).parts`. -/
theorem not_bddBelow_morseActiveSet_iff_mem_top (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : ¬ BddBelow (morseActiveSet W M) ↔
      M ∈ (⊤ : Finpartition (Finset.univ : Finset (UpperGraphPoset V))).parts := by
  obtain ⟨L, hL⟩ := exists_forall_thresholdMorsePartition_eq_top W
  rw [not_bddBelow_iff]; refine ⟨fun hunb ↦ ?_, fun hM a ↦ ?_⟩
  · obtain ⟨lam, hlamS, hlamL⟩ := hunb L; rwa [mem_morseActiveSet_iff, hL lam hlamL.le] at hlamS
  · refine ⟨min L (a - 1), ?_, by linarith [min_le_right L (a - 1)]⟩
    rwa [mem_morseActiveSet_iff, hL _ (min_le_left _ _)]
/-- Asymptotics at $-\infty$: `¬ BddBelow (morseActiveSet W M)` iff `Nonempty V ∧ M = univ`. -/
theorem not_bddBelow_morseActiveSet_iff (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    ¬ BddBelow (morseActiveSet W M) ↔ Nonempty V ∧ M = Finset.univ := by
  rw [not_bddBelow_morseActiveSet_iff_mem_top]
  by_cases hV : Nonempty V
  · have _ : Nonempty V := hV
    rw [Finpartition.parts_top Finset.univ_nonempty.ne_empty, Finset.mem_singleton]
    exact ⟨fun h ↦ ⟨hV, h⟩, And.right⟩
  · have _ : IsEmpty V := not_nonempty_iff.mp hV
    have _ : IsEmpty (UpperGraphPoset V) := (graphPosetEquivSum _).isEmpty
    rw [Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty]; simp [hV]
/-- Reference-matrix form at $-\infty$: `¬ BddBelow (morseActiveSet W M)` iff
`M ∈ (thresholdMorsePartition 0 (-1)).parts`. -/
theorem not_bddBelow_morseActiveSet_iff_zero_neg_one (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : ¬ BddBelow (morseActiveSet W M) ↔
      M ∈ (thresholdMorsePartition (0 : Matrix V V ℝ) (-1)).parts := by
  have htop : thresholdMultivectorField (0 : Matrix V V ℝ) (-1) = ⊤ :=
    wholeSpaceGraphMultivectorField_def (upperTriangularDigraph V) ▸
      thresholdMultivectorField_eq_wholeSpace_of_forall_lt fun _ _ _ ↦ by norm_num
  rw [not_bddBelow_morseActiveSet_iff_mem_top, thresholdMorsePartition_def, htop,
    morsePartition_top]
/-- Matrix-independence of `BddAbove (morseActiveSet W M)`. -/
theorem bddAbove_morseActiveSet_iff_bddAbove (W W' : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) :
    BddAbove (morseActiveSet W M) ↔ BddAbove (morseActiveSet W' M) :=
  not_iff_not.mp
    ((not_bddAbove_morseActiveSet_iff W M).trans (not_bddAbove_morseActiveSet_iff W' M).symm)
/-- Matrix-independence of `BddBelow (morseActiveSet W M)`. -/
theorem bddBelow_morseActiveSet_iff_bddBelow (W W' : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) :
    BddBelow (morseActiveSet W M) ↔ BddBelow (morseActiveSet W' M) :=
  not_iff_not.mp
    ((not_bddBelow_morseActiveSet_iff W M).trans (not_bddBelow_morseActiveSet_iff W' M).symm)
/-- When `[Nontrivial V]`, every `morseActiveSet W M` is bounded below or bounded above. -/
theorem bddBelow_or_bddAbove_morseActiveSet [Nontrivial V] (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) :
    BddBelow (morseActiveSet W M) ∨ BddAbove (morseActiveSet W M) := by
  by_contra! h; obtain ⟨_, rfl⟩ := (not_bddBelow_morseActiveSet_iff W M).mp h.1
  obtain ⟨x, hx⟩ := (not_bddAbove_morseActiveSet_iff W Finset.univ).mp h.2
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hu : (GraphPoset.vertex u : UpperGraphPoset V) = x :=
    Finset.mem_singleton.mp (hx ▸ Finset.mem_univ _)
  have hv : (GraphPoset.vertex v : UpperGraphPoset V) = x :=
    Finset.mem_singleton.mp (hx ▸ Finset.mem_univ _)
  exact huv (GraphPoset.vertex.inj (hu.trans hv.symm))
/-- Specialization of `bddBelow_or_bddAbove_morseActiveSet` to nonempty active sets. -/
theorem bddBelow_or_bddAbove_of_nonempty_morseActiveSet [Nontrivial V] {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (_ : (morseActiveSet W M).Nonempty) :
    BddBelow (morseActiveSet W M) ∨ BddAbove (morseActiveSet W M) :=
  bddBelow_or_bddAbove_morseActiveSet W M

/-- Finite Morse bars: subsets $M \subseteq X_G$ with nonempty bounded active lifespan set. -/
def IsFiniteMorseBar (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) : Prop :=
  (morseActiveSet W M).Nonempty ∧ BddBelow (morseActiveSet W M) ∧ BddAbove (morseActiveSet W M)
/-- Definitional unfolding of `IsFiniteMorseBar`. -/
theorem isFiniteMorseBar_def (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    IsFiniteMorseBar W M = ((morseActiveSet W M).Nonempty ∧ BddBelow (morseActiveSet W M) ∧
      BddAbove (morseActiveSet W M)) := by rfl
/-- Characterization of `IsFiniteMorseBar`. -/
@[simp, grind =] theorem isFiniteMorseBar_iff {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} :
    IsFiniteMorseBar W M ↔ (morseActiveSet W M).Nonempty ∧ BddBelow (morseActiveSet W M) ∧
      BddAbove (morseActiveSet W M) := .rfl
/-- Finiteness of the subtype of finite Morse bars of `W`. -/
noncomputable instance instFintypeFiniteMorseBar (W : Matrix V V ℝ) :
    Fintype {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M} := Fintype.ofFinite _
/-- Subset-indexed planar Morse diagram family mapping finite Morse bars to $(\sup S, \inf S)$
and all other subsets to $(0, 0)$. -/
noncomputable def morseDiagramFamily (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    ℝ × ℝ := by
  classical
  exact if BddBelow (morseActiveSet W M) ∧ BddAbove (morseActiveSet W M) then
    intervalPoint 0 (morseActiveSet W M) else (0, 0)
/-- Definitional unfolding of `morseDiagramFamily`. -/
theorem morseDiagramFamily_def (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V))
    [Decidable (BddBelow (morseActiveSet W M) ∧ BddAbove (morseActiveSet W M))] :
    morseDiagramFamily W M =
      if BddBelow (morseActiveSet W M) ∧ BddAbove (morseActiveSet W M) then
        intervalPoint 0 (morseActiveSet W M) else (0, 0) :=
  congrArg (fun inst : Decidable _ ↦
    @ite _ _ inst (intervalPoint 0 (morseActiveSet W M)) (0, 0)) (Subsingleton.elim _ _)
/-- Evaluation of `morseDiagramFamily` on a bounded active set. -/
theorem morseDiagramFamily_of_bdd {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hbL : BddBelow (morseActiveSet W M)) (hbU : BddAbove (morseActiveSet W M)) :
    morseDiagramFamily W M = intervalPoint 0 (morseActiveSet W M) := by
  classical rw [morseDiagramFamily_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hbL, hbU⟩).elim]
/-- Evaluation of `morseDiagramFamily` on a finite Morse bar. -/
theorem morseDiagramFamily_of_isFiniteMorseBar {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (h : IsFiniteMorseBar W M) :
    morseDiagramFamily W M = (sSup (morseActiveSet W M), sInf (morseActiveSet W M)) := by
  rw [morseDiagramFamily_of_bdd h.2.1 h.2.2, intervalPoint_of_nonempty h.1]
/-- Evaluation of `morseDiagramFamily` outside finite Morse bars. -/
theorem morseDiagramFamily_of_not_isFiniteMorseBar {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (h : ¬ IsFiniteMorseBar W M) :
    morseDiagramFamily W M = (0, 0) := by
  classical rw [morseDiagramFamily_def]; split_ifs with hbdd
  · exact intervalPoint_of_not_nonempty fun hne ↦ h ⟨hne, hbdd.1, hbdd.2⟩
  · rfl
/-- `morseDiagramFamily W M` lies off `Set.diagonal ℝ` iff `IsFiniteMorseBar W M`. -/
theorem morseDiagramFamily_notMem_diagonal_iff {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} :
    morseDiagramFamily W M ∉ Set.diagonal ℝ ↔ IsFiniteMorseBar W M := by
  refine ⟨fun hnot ↦ ?_, fun hbar ↦ ?_⟩
  · by_contra hbar; exact hnot (by rw [morseDiagramFamily_of_not_isFiniteMorseBar hbar]; rfl)
  · rw [morseDiagramFamily_of_bdd hbar.2.1 hbar.2.2]
    exact intervalPoint_morseActiveSet_notMem_diagonal 0 hbar.1 hbar.2.1 hbar.2.2

/-- Finite-bar Morse persistence diagram mapping `{M // IsFiniteMorseBar W M}` to
$(\sup S_M, \inf S_M)$. -/
noncomputable def morsePersistenceDiagram (W : Matrix V V ℝ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) : ℝ × ℝ :=
  (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1))
/-- Definitional unfolding of `morsePersistenceDiagram`. -/
theorem morsePersistenceDiagram_def (W : Matrix V V ℝ) : morsePersistenceDiagram W =
    fun x ↦ (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1)) := by rfl
/-- Pointwise evaluation of `morsePersistenceDiagram`. -/
@[simp, grind =] theorem morsePersistenceDiagram_apply (W : Matrix V V ℝ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) :
    morsePersistenceDiagram W x = (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1)) := by
  rfl
/-- Every point of `morsePersistenceDiagram W` satisfies $\lambda_d < \lambda_b$. -/
theorem morsePersistenceDiagram_snd_lt_fst (W : Matrix V V ℝ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) :
    (morsePersistenceDiagram W x).2 < (morsePersistenceDiagram W x).1 :=
  csInf_lt_csSup_morseActiveSet x.2.1 x.2.2.1 x.2.2.2
/-- Every point of `morsePersistenceDiagram W` lies off `Set.diagonal ℝ`. -/
theorem morsePersistenceDiagram_notMem_diagonal (W : Matrix V V ℝ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) :
    morsePersistenceDiagram W x ∉ Set.diagonal ℝ :=
  fun h ↦ (morsePersistenceDiagram_snd_lt_fst W x).ne' h
/-- Multiset of finite-bar birth-death points of `W`. -/
noncomputable def morsePersistenceMultiset (W : Matrix V V ℝ) : Multiset (ℝ × ℝ) :=
  offDiagMultiset (morseDiagramFamily W)
/-- Definitional unfolding of `morsePersistenceMultiset`. -/
theorem morsePersistenceMultiset_def (W : Matrix V V ℝ) :
    morsePersistenceMultiset W = offDiagMultiset (morseDiagramFamily W) := by rfl
private def finiteBarEquivOffDiag (W : Matrix V V ℝ) :
    {M // IsFiniteMorseBar W M} ≃ {M // morseDiagramFamily W M ∉ Set.diagonal ℝ} :=
  Equiv.subtypeEquivRight fun _ ↦ morseDiagramFamily_notMem_diagonal_iff.symm
/-- Bottleneck distance between `morsePersistenceDiagram`s agrees with `morseDiagramFamily`s. -/
theorem diagBottleneckDist_morsePersistenceDiagram_eq (W W' : Matrix V V ℝ) :
    diagBottleneckDist (morsePersistenceDiagram W) (morsePersistenceDiagram W') =
      diagBottleneckDist (morseDiagramFamily W) (morseDiagramFamily W') := by
  let _ : Fintype {M // morseDiagramFamily W M ∉ Set.diagonal ℝ} := Fintype.ofFinite _
  let _ : Fintype {M // morseDiagramFamily W' M ∉ Set.diagonal ℝ} := Fintype.ofFinite _
  have h₁ : morsePersistenceDiagram W =
      (fun y : {M // morseDiagramFamily W M ∉ Set.diagonal ℝ} ↦ morseDiagramFamily W y.1) ∘
        finiteBarEquivOffDiag W :=
    funext fun x ↦ (morseDiagramFamily_of_isFiniteMorseBar x.2).symm
  have h₂ : morsePersistenceDiagram W' =
      (fun y : {M // morseDiagramFamily W' M ∉ Set.diagonal ℝ} ↦ morseDiagramFamily W' y.1) ∘
        finiteBarEquivOffDiag W' :=
    funext fun x ↦ (morseDiagramFamily_of_isFiniteMorseBar x.2).symm
  rw [h₁, h₂, diagBottleneckDist_comp_equiv, diagBottleneckDist_subtype_notMem_diagonal]
/-- Off-diagonal multiset of `morsePersistenceDiagram W` equals `morsePersistenceMultiset W`. -/
@[simp] theorem offDiagMultiset_morsePersistenceDiagram (W : Matrix V V ℝ) :
    offDiagMultiset (morsePersistenceDiagram W) = morsePersistenceMultiset W := by
  let _ : Fintype {M // morseDiagramFamily W M ∉ Set.diagonal ℝ} := Fintype.ofFinite _
  have h : morsePersistenceDiagram W =
      (fun y : {M // morseDiagramFamily W M ∉ Set.diagonal ℝ} ↦ morseDiagramFamily W y.1) ∘
        finiteBarEquivOffDiag W :=
    funext fun x ↦ (morseDiagramFamily_of_isFiniteMorseBar x.2).symm
  refine (diagBottleneckDist_eq_zero_iff_offDiagMultiset_eq _ _).mp ?_
  rw [h, diagBottleneckDist_comp_equiv_left, diagBottleneckDist_subtype_notMem_diagonal_left,
    diagBottleneckDist_self]
/-- Windowed active threshold set `morseActiveSet W M ∩ Set.Icc a b` on `[a, b]`. -/
def windowedMorseActiveSet (a b : ℝ) (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : Set ℝ := morseActiveSet W M ∩ Set.Icc a b
/-- Definitional unfolding of `windowedMorseActiveSet`. -/
theorem windowedMorseActiveSet_def (a b : ℝ) (W : Matrix V V ℝ) (M : Finset (UpperGraphPoset V)) :
    windowedMorseActiveSet a b W M = morseActiveSet W M ∩ Set.Icc a b := by rfl
/-- Membership characterization for `windowedMorseActiveSet`. -/
@[simp, grind =] theorem mem_windowedMorseActiveSet_iff {a b : ℝ} {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} {lam : ℝ} :
    lam ∈ windowedMorseActiveSet a b W M ↔ lam ∈ morseActiveSet W M ∧ lam ∈ Set.Icc a b := .rfl
/-- Order-convexity of `windowedMorseActiveSet a b W M`. -/
theorem ordConnected_windowedMorseActiveSet (a b : ℝ) (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : (windowedMorseActiveSet a b W M).OrdConnected :=
  ⟨fun _ hx _ hz _ hy ↦
    ⟨(ordConnected_morseActiveSet W M).out hx.1 hz.1 hy, Set.ordConnected_Icc.out hx.2 hz.2 hy⟩⟩
/-- Lower boundedness of `windowedMorseActiveSet a b W M`. -/
theorem bddBelow_windowedMorseActiveSet (a b : ℝ) (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : BddBelow (windowedMorseActiveSet a b W M) :=
  ⟨a, fun _ hx ↦ hx.2.1⟩
/-- Upper boundedness of `windowedMorseActiveSet a b W M`. -/
theorem bddAbove_windowedMorseActiveSet (a b : ℝ) (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : BddAbove (windowedMorseActiveSet a b W M) :=
  ⟨b, fun _ hx ↦ hx.2.2⟩
/-- Windowed Morse persistence diagram on `[a, b]`. -/
noncomputable def windowedMorseDiagram (a b : ℝ) (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : ℝ × ℝ := intervalPoint a (windowedMorseActiveSet a b W M)
/-- Definitional unfolding of `windowedMorseDiagram`. -/
theorem windowedMorseDiagram_def (a b : ℝ) (W : Matrix V V ℝ) : windowedMorseDiagram a b W =
    fun M ↦ intervalPoint a (windowedMorseActiveSet a b W M) := by rfl
/-- Pointwise evaluation of `windowedMorseDiagram`. -/
@[simp, grind =] theorem windowedMorseDiagram_apply (a b : ℝ) (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) :
    windowedMorseDiagram a b W M = intervalPoint a (windowedMorseActiveSet a b W M) := by rfl
/-- Extended Morse persistence point of `M`, recording finite bars and $\pm\infty$ rays. -/
noncomputable def extendedMorsePoint (W : Matrix V V ℝ)
    (M : Finset (UpperGraphPoset V)) : ExtendedDiagramPoint := by
  classical
  let S := morseActiveSet W M
  exact if S.Nonempty then
    if BddBelow S then
      if BddAbove S then .finite (sSup S) (sInf S) else .birthInf (sInf S)
    else
      if BddAbove S then .deathNegInf (sSup S) else .finite 0 0
  else .finite 0 0
/-- Evaluation of `extendedMorsePoint` when `morseActiveSet W M` is bounded at both ends. -/
theorem extendedMorsePoint_of_bdd {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hbL : BddBelow (morseActiveSet W M)) (hbU : BddAbove (morseActiveSet W M)) :
    extendedMorsePoint W M =
      ExtendedDiagramPoint.ofPair (intervalPoint 0 (morseActiveSet W M)) := by
  classical dsimp only [extendedMorsePoint]; split_ifs with hne
  · rw [intervalPoint_of_nonempty hne, ExtendedDiagramPoint.ofPair_def]
  · rw [intervalPoint_of_not_nonempty hne, ExtendedDiagramPoint.ofPair_def]
/-- Evaluation of `extendedMorsePoint` on a finite Morse bar. -/
theorem extendedMorsePoint_of_isFiniteMorseBar {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (h : IsFiniteMorseBar W M) :
    extendedMorsePoint W M = .finite (sSup (morseActiveSet W M)) (sInf (morseActiveSet W M)) := by
  rw [extendedMorsePoint_of_bdd h.2.1 h.2.2, intervalPoint_of_nonempty h.1,
    ExtendedDiagramPoint.ofPair_def]
/-- Evaluation of `extendedMorsePoint` on an upward-infinite ray (`BddBelow ∧ ¬ BddAbove`). -/
theorem extendedMorsePoint_of_not_bddAbove {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hbL : BddBelow (morseActiveSet W M)) (hunb : ¬ BddAbove (morseActiveSet W M)) :
    extendedMorsePoint W M = .birthInf (sInf (morseActiveSet W M)) := by
  have hne : (morseActiveSet W M).Nonempty := by
    by_contra hemp; exact hunb (Set.not_nonempty_iff_eq_empty.mp hemp ▸ bddAbove_empty)
  classical dsimp only [extendedMorsePoint]; split_ifs; rfl
/-- Evaluation of `extendedMorsePoint` on a downward-infinite ray (`¬ BddBelow ∧ BddAbove`). -/
theorem extendedMorsePoint_of_not_bddBelow {W : Matrix V V ℝ} {M : Finset (UpperGraphPoset V)}
    (hunb : ¬ BddBelow (morseActiveSet W M)) (hbU : BddAbove (morseActiveSet W M)) :
    extendedMorsePoint W M = .deathNegInf (sSup (morseActiveSet W M)) := by
  have hne : (morseActiveSet W M).Nonempty := by
    by_contra hemp; exact hunb (Set.not_nonempty_iff_eq_empty.mp hemp ▸ bddBelow_empty)
  classical dsimp only [extendedMorsePoint]; split_ifs; rfl
/-- Evaluation of `extendedMorsePoint` when `morseActiveSet W M` is bi-unbounded. -/
theorem extendedMorsePoint_of_not_bddBelow_of_not_bddAbove {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (hunbL : ¬ BddBelow (morseActiveSet W M))
    (hunbU : ¬ BddAbove (morseActiveSet W M)) : extendedMorsePoint W M = .finite 0 0 := by
  classical dsimp only [extendedMorsePoint]; split_ifs <;> rfl
/-- Conley-enriched persistence tuple $(\lambda_b, \lambda_d, k, \beta_k(M; K))$ over `K`. -/
noncomputable def conleyEnrichedTuple (K : Type*) [Field K] (W : Matrix V V ℝ) (k : ℕ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) : ℝ × ℝ × ℕ × ℕ :=
  ((morsePersistenceDiagram W x).1, (morsePersistenceDiagram W x).2, k,
    conleyBetti K (↑x.1 : Set (UpperGraphPoset V)) k)
/-- Definitional unfolding of `conleyEnrichedTuple`. -/
theorem conleyEnrichedTuple_def (K : Type*) [Field K] (W : Matrix V V ℝ) (k : ℕ) :
    conleyEnrichedTuple K W k = fun x ↦
      ((morsePersistenceDiagram W x).1, (morsePersistenceDiagram W x).2, k,
        conleyBetti K (↑x.1 : Set (UpperGraphPoset V)) k) := by rfl
/-- Pointwise evaluation of `conleyEnrichedTuple`. -/
@[simp, grind =] theorem conleyEnrichedTuple_apply (K : Type*) [Field K] (W : Matrix V V ℝ)
    (k : ℕ) (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) :
    conleyEnrichedTuple K W k x = (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1), k,
      conleyBetti K (↑x.1 : Set (UpperGraphPoset V)) k) := by rfl
/-- In degree `k + 2`, the Betti component of `conleyEnrichedTuple` vanishes. -/
theorem conleyEnrichedTuple_gt_one (K : Type*) [Field K] (W : Matrix V V ℝ) (k : ℕ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) :
    conleyEnrichedTuple K W (k + 2) x =
      (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1), k + 2, 0) := by
  rw [conleyEnrichedTuple_apply, conleyBetti_graphPoset_gt_one]
/-- Multiset of Conley-enriched tuples $(\lambda_b, \lambda_d, k, \beta_k)$ of `W`. -/
noncomputable def conleyEnrichedMultiset (K : Type*) [Field K] (W : Matrix V V ℝ) (k : ℕ) :
    Multiset (ℝ × ℝ × ℕ × ℕ) := Finset.univ.val.map (conleyEnrichedTuple K W k)
/-- Definitional unfolding of `conleyEnrichedMultiset`. -/
theorem conleyEnrichedMultiset_def (K : Type*) [Field K] (W : Matrix V V ℝ) (k : ℕ) :
    conleyEnrichedMultiset K W k = Finset.univ.val.map (conleyEnrichedTuple K W k) := by rfl
/-- Finite Morse bars of `W` whose $k$-th Conley Betti number over `K` equals `β`. -/
abbrev ConleyFiniteMorseBar (K : Type*) [Field K] (W : Matrix V V ℝ) (k β : ℕ) : Type _ :=
  {M : Finset (UpperGraphPoset V) //
    IsFiniteMorseBar W M ∧ conleyBetti K (↑M : Set (UpperGraphPoset V)) k = β}
/-- `Fintype` instance on `ConleyFiniteMorseBar K W k β`. -/
noncomputable instance instFintypeConleyFiniteMorseBar (K : Type*) [Field K] (W : Matrix V V ℝ)
    (k β : ℕ) : Fintype (ConleyFiniteMorseBar K W k β) := Fintype.ofFinite _
/-- Fibered Conley-enriched finite-bar persistence diagram at degree `k` and Betti number `β`. -/
noncomputable def conleyEnrichedFiberDiagram (K : Type*) [Field K] (W : Matrix V V ℝ) (k β : ℕ)
    (x : ConleyFiniteMorseBar K W k β) : ℝ × ℝ :=
  (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1))
/-- Definitional unfolding of `conleyEnrichedFiberDiagram`. -/
theorem conleyEnrichedFiberDiagram_def (K : Type*) [Field K] (W : Matrix V V ℝ) (k β : ℕ) :
    conleyEnrichedFiberDiagram K W k β =
      fun x ↦ (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1)) := by rfl
/-- Pointwise evaluation of `conleyEnrichedFiberDiagram`. -/
@[simp, grind =] theorem conleyEnrichedFiberDiagram_apply (K : Type*) [Field K]
    (W : Matrix V V ℝ) (k β : ℕ) (x : ConleyFiniteMorseBar K W k β) :
    conleyEnrichedFiberDiagram K W k β x =
      (sSup (morseActiveSet W x.1), sInf (morseActiveSet W x.1)) := by rfl
/-- Fibered windowed Conley-enriched persistence diagram on `[a, b]` at `(k, β)`. -/
noncomputable def windowedConleyEnrichedFiberDiagram (a b : ℝ) (K : Type*) [Field K]
    (W : Matrix V V ℝ) (k β : ℕ) (x : ConleyMorseSubset K V k β) : ℝ × ℝ :=
  windowedMorseDiagram a b W x.1
/-- Definitional unfolding of `windowedConleyEnrichedFiberDiagram`. -/
theorem windowedConleyEnrichedFiberDiagram_def (a b : ℝ) (K : Type*) [Field K]
    (W : Matrix V V ℝ) (k β : ℕ) :
    windowedConleyEnrichedFiberDiagram a b K W k β = fun x ↦ windowedMorseDiagram a b W x.1 := by
  rfl
/-- Pointwise evaluation of `windowedConleyEnrichedFiberDiagram`. -/
@[simp, grind =] theorem windowedConleyEnrichedFiberDiagram_apply (a b : ℝ) (K : Type*) [Field K]
    (W : Matrix V V ℝ) (k β : ℕ) (x : ConleyMorseSubset K V k β) :
    windowedConleyEnrichedFiberDiagram a b K W k β x = windowedMorseDiagram a b W x.1 := by rfl
/-- Fibered extended Conley-enriched persistence diagram at `(k, β)`. -/
noncomputable def extendedConleyEnrichedFiberDiagram (K : Type*) [Field K] (W : Matrix V V ℝ)
    (k β : ℕ) (x : ConleyMorseSubset K V k β) : ExtendedDiagramPoint :=
  extendedMorsePoint W x.1
/-- Definitional unfolding of `extendedConleyEnrichedFiberDiagram`. -/
theorem extendedConleyEnrichedFiberDiagram_def (K : Type*) [Field K] (W : Matrix V V ℝ)
    (k β : ℕ) :
    extendedConleyEnrichedFiberDiagram K W k β = fun x ↦ extendedMorsePoint W x.1 := by rfl
/-- Pointwise evaluation of `extendedConleyEnrichedFiberDiagram`. -/
@[simp, grind =] theorem extendedConleyEnrichedFiberDiagram_apply (K : Type*) [Field K]
    (W : Matrix V V ℝ) (k β : ℕ) (x : ConleyMorseSubset K V k β) :
    extendedConleyEnrichedFiberDiagram K W k β x = extendedMorsePoint W x.1 := by rfl
end ThresholdMorseFiltration

/-! ### 3. Finiteness of the Morse diagram and critical-threshold localization -/

section FiniteDiagramAndCriticalLocalization
variable {V : Type*} [Fintype V] [LinearOrder V]
/-- Finiteness of the set of all Morse sets appearing across the real filtration of `W`. -/
theorem finite_iUnion_thresholdMorsePartition_parts (W : Matrix V V ℝ) :
    (⋃ lam : ℝ, ((thresholdMorsePartition W lam).parts :
      Set (Finset (UpperGraphPoset V)))).Finite := Set.toFinite _
/-- Cardinality of `morsePersistenceMultiset W` equals the number of finite Morse bars of `W`. -/
theorem card_morsePersistenceMultiset_eq (W : Matrix V V ℝ) :
    Multiset.card (morsePersistenceMultiset W) =
      Fintype.card {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M} := by
  classical
  rw [← offDiagMultiset_morsePersistenceDiagram, offDiagMultiset_def,
    Multiset.filter_eq_self.mpr fun p hp ↦ ?_, Multiset.card_map, Finset.card_val,
    Finset.card_univ]
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hp
  exact morsePersistenceDiagram_notMem_diagonal W x
/-- Around any `c ∉ criticalThresholds W`, `thresholdMultivectorField W` is constant on
`Set.Ioo (c - δ) (c + δ)`. -/
theorem exists_Ioo_thresholdMultivectorField_eq_of_notMem_criticalThresholds {W : Matrix V V ℝ}
    {c : ℝ} (hc : c ∉ criticalThresholds W) :
    ∃ δ > 0, ∀ mu ∈ Set.Ioo (c - δ) (c + δ),
      thresholdMultivectorField W mu = thresholdMultivectorField W c := by
  classical
  let D : Finset ℝ := (criticalThresholds W).image fun t ↦ |t - c|
  have hpos : ∀ d ∈ D, 0 < d := fun d hd ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    exact abs_sub_pos.mpr fun htc ↦ hc (htc ▸ ht)
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ t ∈ criticalThresholds W, δ ≤ |t - c| := by
    by_cases hD : D.Nonempty
    · exact ⟨D.min' hD, hpos _ (D.min'_mem hD),
        fun t ht ↦ D.min'_le _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)⟩
    · exact ⟨1, zero_lt_one, fun t ht ↦ (hD ⟨|t - c|, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩).elim⟩
  have hno : ∀ {x y : ℝ}, c - δ < x → x ≤ y → y < c + δ →
      ∀ t ∈ criticalThresholds W, ¬ (x < t ∧ t ≤ y) := fun hx _ hy t ht ⟨hxt, hty⟩ ↦ by
    linarith [(abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩ : |t - c| < δ), hle t ht]
  refine ⟨δ, hδ, fun mu hmu ↦ ?_⟩
  rcases le_total mu c with hmuc | hcmu
  · exact thresholdMultivectorField_eq_of_no_critical_in_Ioc hmuc (hno hmu.1 hmuc (by linarith))
  · exact (thresholdMultivectorField_eq_of_no_critical_in_Ioc hcmu
      (hno (by linarith) hcmu hmu.2)).symm
/-- **Critical-threshold localization of births**: `sSup S ∈ criticalThresholds W`. -/
theorem csSup_morseActiveSet_mem_criticalThresholds {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (hne : (morseActiveSet W M).Nonempty)
    (hbU : BddAbove (morseActiveSet W M)) :
    sSup (morseActiveSet W M) ∈ criticalThresholds W := by
  set b := sSup (morseActiveSet W M); by_contra hb
  obtain ⟨δ, hδ, heq⟩ := exists_Ioo_thresholdMultivectorField_eq_of_notMem_criticalThresholds hb
  obtain ⟨x, hxS, hbx⟩ := (lt_csSup_iff hbU hne).mp (sub_lt_self b hδ)
  have hx_Ioo : x ∈ Set.Ioo (b - δ) (b + δ) :=
    ⟨hbx, lt_of_le_of_lt (le_csSup hbU hxS) (by linarith)⟩
  have hmid_mem : b + δ / 2 ∈ morseActiveSet W M := by
    rw [mem_morseActiveSet_iff, thresholdMorsePartition_def,
      heq _ ⟨by linarith, by linarith⟩, ← heq x hx_Ioo]
    exact hxS
  linarith [le_csSup hbU hmid_mem]
/-- **Critical-threshold localization of deaths**: `sInf S ∈ criticalThresholds W`. -/
theorem csInf_morseActiveSet_mem_criticalThresholds {W : Matrix V V ℝ}
    {M : Finset (UpperGraphPoset V)} (hne : (morseActiveSet W M).Nonempty)
    (hbL : BddBelow (morseActiveSet W M)) :
    sInf (morseActiveSet W M) ∈ criticalThresholds W := by
  set d := sInf (morseActiveSet W M); by_contra hd
  obtain ⟨δ, hδ, heq⟩ := exists_Ioo_thresholdMultivectorField_eq_of_notMem_criticalThresholds hd
  obtain ⟨x, hxS, hxd⟩ := (csInf_lt_iff hbL hne).mp (lt_add_of_pos_right d hδ)
  have hx_Ioo : x ∈ Set.Ioo (d - δ) (d + δ) :=
    ⟨lt_of_lt_of_le (by linarith) (csInf_le hbL hxS), hxd⟩
  have hmid_mem : d - δ / 2 ∈ morseActiveSet W M := by
    rw [mem_morseActiveSet_iff, thresholdMorsePartition_def,
      heq _ ⟨by linarith, by linarith⟩, ← heq x hx_Ioo]
    exact hxS
  linarith [csInf_le hbL hmid_mem]
/-- Both coordinates of any point of `morsePersistenceDiagram W` lie in `criticalThresholds W`. -/
theorem morsePersistenceDiagram_mem_criticalThresholds (W : Matrix V V ℝ)
    (x : {M : Finset (UpperGraphPoset V) // IsFiniteMorseBar W M}) :
    (morsePersistenceDiagram W x).1 ∈ criticalThresholds W ∧
      (morsePersistenceDiagram W x).2 ∈ criticalThresholds W :=
  ⟨csSup_morseActiveSet_mem_criticalThresholds x.2.1 x.2.2.2,
    csInf_morseActiveSet_mem_criticalThresholds x.2.1 x.2.2.1⟩
end FiniteDiagramAndCriticalLocalization

/-! ### 4. Perturbation of the filtration and Morse refinement -/

section FiltrationPerturbation
open scoped Matrix.Norms.Elementwise
variable {V : Type*} [Fintype V] [LinearOrder V]
/-- Filtration stability under $\varepsilon$-perturbation: for `‖W - W'‖ ≤ ε` and all `lam : ℝ`,
`thresholdMultivectorField W (lam + ε) ≤ thresholdMultivectorField W' lam` and
`thresholdMultivectorField W' lam ≤ thresholdMultivectorField W (lam - ε)`. -/
theorem filtration_stability {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) (lam : ℝ) :
    thresholdMultivectorField W (lam + ε) ≤ thresholdMultivectorField W' lam ∧
      thresholdMultivectorField W' lam ≤ thresholdMultivectorField W (lam - ε) := by
  refine ⟨thresholdMultivectorField_mono_of_imp fun i j _ hlt ↦ ?_,
    thresholdMultivectorField_mono_of_imp fun i j _ hlt ↦ ?_⟩
  · linarith [(abs_sub_le_iff.mp (abs_sub_apply_le_of_matrix_sub_norm_le h i j)).1]
  · linarith [(abs_sub_le_iff.mp (abs_sub_apply_le_of_matrix_sub_norm_le h i j)).2]
/-- Specialization of `filtration_stability` to unit-interval thresholds `lam ∈ Set.Icc 0 1`. -/
theorem filtration_stability_unitInterval {W W' : Matrix V V ℝ} {ε lam : ℝ} (h : ‖W - W'‖ ≤ ε)
    (_ : lam ∈ Set.Icc (0 : ℝ) 1) :
    thresholdMultivectorField W (lam + ε) ≤ thresholdMultivectorField W' lam ∧
      thresholdMultivectorField W' lam ≤ thresholdMultivectorField W (lam - ε) :=
  filtration_stability h lam
/-- Formulation of `filtration_stability` via `relMatrixSupDist W W' ≤ ε`. -/
theorem filtration_stability_of_relMatrixSupDist_le {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : relMatrixSupDist W W' ≤ ε) (lam : ℝ) :
    thresholdMultivectorField W (lam + ε) ≤ thresholdMultivectorField W' lam ∧
      thresholdMultivectorField W' lam ≤ thresholdMultivectorField W (lam - ε) :=
  filtration_stability (relMatrixSupDist_eq_norm W W' ▸ h) lam
/-- Morse refinement under $\varepsilon$-perturbation: for `‖W - W'‖ ≤ ε` and all `lam : ℝ`,
`thresholdMorsePartition W (lam + ε) ≤ thresholdMorsePartition W' lam` and
`thresholdMorsePartition W' lam ≤ thresholdMorsePartition W (lam - ε)`. -/
theorem morse_refinement {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) (lam : ℝ) :
    thresholdMorsePartition W (lam + ε) ≤ thresholdMorsePartition W' lam ∧
      thresholdMorsePartition W' lam ≤ thresholdMorsePartition W (lam - ε) :=
  let ⟨h₁, h₂⟩ := filtration_stability h lam
  ⟨morsePartition_mono h₁, morsePartition_mono h₂⟩
/-- Explicit blockwise inclusion form of `morse_refinement` matching partition refinement. -/
theorem morse_refinement_subset {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) (lam : ℝ) :
    (∀ M₁ ∈ (thresholdMorsePartition W (lam + ε)).parts,
      ∃ M₂ ∈ (thresholdMorsePartition W' lam).parts, M₁ ⊆ M₂) ∧
      (∀ M₂ ∈ (thresholdMorsePartition W' lam).parts,
        ∃ M₃ ∈ (thresholdMorsePartition W (lam - ε)).parts, M₂ ⊆ M₃) :=
  morse_refinement h lam
/-- Formulation of `morse_refinement` via `relMatrixSupDist W W' ≤ ε`. -/
theorem morse_refinement_of_relMatrixSupDist_le {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : relMatrixSupDist W W' ≤ ε) (lam : ℝ) :
    thresholdMorsePartition W (lam + ε) ≤ thresholdMorsePartition W' lam ∧
      thresholdMorsePartition W' lam ≤ thresholdMorsePartition W (lam - ε) :=
  morse_refinement (relMatrixSupDist_eq_norm W W' ▸ h) lam
/-- Active-set $\varepsilon$-sandwich corollary: `mu - ε, mu + ε ∈ morseActiveSet W M` implies
`mu ∈ morseActiveSet W' M` whenever `‖W - W'‖ ≤ ε`. -/
theorem morseActiveSet_sandwich {W W' : Matrix V V ℝ} {ε mu : ℝ} {M : Finset (UpperGraphPoset V)}
    (h : ‖W - W'‖ ≤ ε) (hL : mu - ε ∈ morseActiveSet W M) (hU : mu + ε ∈ morseActiveSet W M) :
    mu ∈ morseActiveSet W' M :=
  let ⟨hr₁, hr₂⟩ := morse_refinement h mu
  mem_parts_of_finpartition_sandwich hr₁ hr₂ hU hL
/-- Formulation of `morseActiveSet_sandwich` via `relMatrixSupDist W W' ≤ ε`. -/
theorem morseActiveSet_sandwich_of_relMatrixSupDist_le {W W' : Matrix V V ℝ} {ε mu : ℝ}
    {M : Finset (UpperGraphPoset V)} (h : relMatrixSupDist W W' ≤ ε)
    (hL : mu - ε ∈ morseActiveSet W M) (hU : mu + ε ∈ morseActiveSet W M) :
    mu ∈ morseActiveSet W' M :=
  morseActiveSet_sandwich (relMatrixSupDist_eq_norm W W' ▸ h) hL hU
/-- Windowed active-set $\varepsilon$-sandwich on `[a, b]`. -/
theorem windowedMorseActiveSet_sandwich (a b : ℝ) {W W' : Matrix V V ℝ} {ε mu : ℝ}
    {M : Finset (UpperGraphPoset V)} (h : ‖W - W'‖ ≤ ε)
    (hL : mu - ε ∈ windowedMorseActiveSet a b W M)
    (hU : mu + ε ∈ windowedMorseActiveSet a b W M) : mu ∈ windowedMorseActiveSet a b W' M :=
  have hε : 0 ≤ ε := nonneg_of_matrix_sub_norm_le h
  ⟨morseActiveSet_sandwich h hL.1 hU.1, by linarith [hL.2.1], by linarith [hU.2.2]⟩
end FiltrationPerturbation

end Papers.arxiv_2603_00677
