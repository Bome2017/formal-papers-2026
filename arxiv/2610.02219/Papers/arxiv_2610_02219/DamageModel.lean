module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Existence of an infinite family
   of substrates satisfying all the postulates of integrated information theory, exclusion
   included, with arbitrarily large integrated information", arXiv:2610.02219 (v1),
   https://arxiv.org/abs/2610.02219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SystemIntegratedInfo
public import Papers.arxiv_2610_02219.CycleSubstrate

/-!
# Combinatorial Damage Reduction for the Window-3 Cycle

Formalization of the combinatorial damage model for directional system partitions on candidate
subsystems $S \subseteq \mathbb{Z}/N\mathbb{Z}$ of the window-$3$ cyclic binary substrate
$\mathscr{A}_N$ from Section 4 (`prop:damage` and `prop:competitor`) of A. Mayeux, *Existence of an
infinite family of substrates satisfying all the postulates of integrated information theory,
exclusion included, with arbitrarily large integrated information* (arXiv:2610.02219v1).

## Main declarations

- `Papers.arxiv_2610_02219.liveInputs`: Active inputs
  $\{i \in S : i = j + 1 \text{ or } i = j + 2\}$ of a unit $j \in S$.
- `Papers.arxiv_2610_02219.isDamaged`: Predicate asserting that some live input of $j \in S$ lies
  in `InformationTheory.unitCutSet θ j`.
- `Papers.arxiv_2610_02219.damagedCount`: Number $\mathrm{dmg}(\theta)$ of units in $S$ damaged
  by $\theta$.
- `Papers.arxiv_2610_02219.dmgVal`: Combinatorial damage value $\mathrm{dmgval}(S)$ maximizing
  $\mathrm{dmg}(\theta)$ over partitions minimizing $\mathrm{dmg}(\theta)/\mathcal{N}(\theta)$.
- `Papers.arxiv_2610_02219.circSubLinMap`: Principal $\mathbb{F}_2$-linear operator $C_S$ of the
  conditioned subsystem on $S$.
- `Papers.arxiv_2610_02219.cutLinearMap_circSubLinMap_ne_zero_iff`: Equivalence between
  nonvanishing of `InformationTheory.cutLinearMap (circSubLinMap N S) θ j` and `isDamaged N S θ j`.
- `Papers.arxiv_2610_02219.sysPhiEffect_circNet_sub`: Exact identity
  $\varphi_e(\theta) = \mathrm{dmg}(\theta)$ on every conditioned subsystem.
- `Papers.arxiv_2610_02219.sysPhiPart_circNet_sub_le_damagedCount`: Universal upper bound
  $\varphi(\theta) \le \mathrm{dmg}(\theta)$.
- `Papers.arxiv_2610_02219.sysPhiPart_circNet_univ` and
  `Papers.arxiv_2610_02219.sysPhi_circNet_univ`: Damage reduction on the full cycle
  (`prop:damage`).
- `Papers.arxiv_2610_02219.sysPhiPart_circNet_sub_of_two_adj_notMem` and
  `Papers.arxiv_2610_02219.sysPhi_circNet_sub_of_two_adj_notMem`: Exact damage reduction on
  subsystems with nonsingular principal submatrix `circSubLinMap N S`, paired with counterexamples
  `prop_competitor_counterexample_mod_three` and `prop_competitor_counterexample_not_dvd_three`
  showing that `prop:competitor` fails when $\mathrm{corank}(C_S) > 0$.
-/

public section

namespace Papers.arxiv_2610_02219

/-! ### 1. Live Inputs, Damaged Units, and Combinatorial Damage Value -/

/-- Live inputs of a unit `j : S` inside a candidate subset `S : Finset (ZMod N)`: the units
`i : S` equal to `j.1 + 1` or `j.1 + 2` in `ZMod N`. -/
def liveInputs (N : ℕ) (S : Finset (ZMod N)) (j : S) : Finset S :=
  Finset.univ.filter fun i : S ↦ i.1 = j.1 + 1 ∨ i.1 = j.1 + 2

/-- Definitional unfolding of `liveInputs`. -/
theorem liveInputs_def (N : ℕ) (S : Finset (ZMod N)) (j : S) :
    liveInputs N S j = Finset.univ.filter fun i : S ↦ i.1 = j.1 + 1 ∨ i.1 = j.1 + 2 := by rfl

/-- Membership characterization for `liveInputs`. -/
@[simp, grind =]
theorem mem_liveInputs_iff (N : ℕ) (S : Finset (ZMod N)) (j i : S) :
    i ∈ liveInputs N S j ↔ i.1 = j.1 + 1 ∨ i.1 = j.1 + 2 := by
  simp [liveInputs_def]

/-- A unit `j : S` is *damaged* by a directional system partition `θ` when at least one of its
live inputs in `S` lies in `InformationTheory.unitCutSet θ j`. -/
def isDamaged (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) (j : S) : Prop :=
  (liveInputs N S j ∩ InformationTheory.unitCutSet θ j).Nonempty

/-- Definitional unfolding of `isDamaged`. -/
theorem isDamaged_def (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) (j : S) :
    isDamaged N S θ j = (liveInputs N S j ∩ InformationTheory.unitCutSet θ j).Nonempty := by rfl

/-- Explicit existential characterization of `isDamaged`. -/
@[simp, grind =]
theorem isDamaged_iff (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) (j : S) :
    isDamaged N S θ j ↔
      ∃ i : S, (i.1 = j.1 + 1 ∨ i.1 = j.1 + 2) ∧ i ∈ InformationTheory.unitCutSet θ j := by
  simp [isDamaged_def, Finset.Nonempty]

instance decidablePred_isDamaged (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    DecidablePred (isDamaged N S θ) := by
  intro j
  rw [isDamaged_def]
  exact Finset.decidableNonempty

/-- Number $\mathrm{dmg}(\theta)$ of units in `S` damaged by the directional partition `θ`. -/
def damagedCount (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) : ℕ :=
  (Finset.univ.filter fun j : S ↦ isDamaged N S θ j).card

/-- Definitional unfolding of `damagedCount`. -/
theorem damagedCount_def (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    damagedCount N S θ = (Finset.univ.filter fun j : S ↦ isDamaged N S θ j).card := by rfl

/-- The number of damaged units cannot exceed `S.card`. -/
theorem damagedCount_le_card (N : ℕ) (S : Finset (ZMod N))
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    damagedCount N S θ ≤ S.card := by
  rw [damagedCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma exists_pos_cutCount_sub {N : ℕ} {S : Finset (ZMod N)} (hS : 2 ≤ S.card) :
    ∃ θ : InformationTheory.SystemPartition (Finset.univ : Finset S), 0 < θ.cutCount := by
  have huniv_card : 2 ≤ (Finset.univ : Finset S).card := by simpa using hS
  obtain ⟨j₀, _⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) huniv_card)
  let P : Finset S := {j₀}
  have hP : P ⊆ (Finset.univ : Finset S) := Finset.subset_univ P
  have hPne : P.Nonempty := ⟨j₀, Finset.mem_singleton_self j₀⟩
  have hPc_card : 1 ≤ ((Finset.univ : Finset S) \ P).card := by
    rw [Finset.card_sdiff_of_subset hP, Finset.card_singleton]; omega
  have hPcne : ((Finset.univ : Finset S) \ P).Nonempty := Finset.card_pos.1 hPc_card
  refine ⟨InformationTheory.SystemPartition.ofTwoBlocks hP hPne hPcne .inputs .outputs, ?_⟩
  rw [InformationTheory.SystemPartition.cutCount_ofTwoBlocks_inputs_outputs,
    Finset.card_singleton, one_mul]
  exact hPc_card

/-- Combinatorial damage value $\mathrm{dmgval}(S)$: returns `0` if `S.card < 2`, and otherwise
takes the maximum of `damagedCount N S θ` over partitions `θ` with `0 < θ.cutCount` minimizing
the normalized damage ratio `(damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)`. -/
noncomputable def dmgVal (N : ℕ) (S : Finset (ZMod N)) : ℕ :=
  if hS : 2 ≤ S.card then
    let valid := Finset.univ.filter
      (fun θ : InformationTheory.SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
    have hvalid : valid.Nonempty := by
      obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_sub hS
      exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
    let minRatio := valid.inf' hvalid fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)
    let argMin := valid.filter fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ) = minRatio
    have hargMin : argMin.Nonempty := by
      obtain ⟨θs, hθs_mem, hθs_eq⟩ :=
        Finset.exists_mem_eq_inf' hvalid fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)
      exact ⟨θs, Finset.mem_filter.2 ⟨hθs_mem, hθs_eq.symm⟩⟩
    argMin.sup' hargMin fun θ ↦ damagedCount N S θ
  else 0

/-- Definitional unfolding of `dmgVal`. -/
theorem dmgVal_def (N : ℕ) (S : Finset (ZMod N)) :
    dmgVal N S = if hS : 2 ≤ S.card then
      let valid := Finset.univ.filter
        (fun θ : InformationTheory.SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
      have hvalid : valid.Nonempty := by
        obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_sub hS
        exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
      let minRatio := valid.inf' hvalid fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)
      let argMin := valid.filter fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ) = minRatio
      have hargMin : argMin.Nonempty := by
        obtain ⟨θs, hθs_mem, hθs_eq⟩ :=
          Finset.exists_mem_eq_inf' hvalid fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)
        exact ⟨θs, Finset.mem_filter.2 ⟨hθs_mem, hθs_eq.symm⟩⟩
      argMin.sup' hargMin fun θ ↦ damagedCount N S θ
    else 0 := by rfl

/-- `dmgVal` vanishes when `S.card ≤ 1`. -/
@[simp, grind =]
theorem dmgVal_eq_zero_of_card_le_one (N : ℕ) {S : Finset (ZMod N)} (hS : S.card ≤ 1) :
    dmgVal N S = 0 := by
  rw [dmgVal_def, dite_eq_right (by omega : ¬ 2 ≤ S.card)]

/-! ### 2. Principal Submatrix `circSubLinMap` and Effect-Side Reduction -/

/-- Principal $\mathbb{F}_2$-linear submatrix $C_S$ of the circulant transition operator on a
candidate subsystem `S : Finset (ZMod N)`. -/
def circSubLinMap (N : ℕ) (S : Finset (ZMod N)) :
    (S → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) where
  toFun v j := v j +
    (if h₁ : j.1 + 1 ∈ S then v ⟨j.1 + 1, h₁⟩ else 0) +
    (if h₂ : j.1 + 2 ∈ S then v ⟨j.1 + 2, h₂⟩ else 0)
  map_add' u v := by
    ext j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Definitional unfolding of `circSubLinMap`. -/
theorem circSubLinMap_def (N : ℕ) (S : Finset (ZMod N)) :
    circSubLinMap N S =
      { toFun := fun v j ↦ v j +
          (if h₁ : j.1 + 1 ∈ S then v ⟨j.1 + 1, h₁⟩ else 0) +
          (if h₂ : j.1 + 2 ∈ S then v ⟨j.1 + 2, h₂⟩ else 0)
        map_add' := fun u v ↦ by
          ext j
          simp only [Pi.add_apply]
          split_ifs <;> ring
        map_smul' := fun c v ↦ by
          ext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring } := by rfl

/-- Coordinatewise evaluation of `circSubLinMap`. -/
@[simp, grind =]
theorem circSubLinMap_apply (N : ℕ) (S : Finset (ZMod N))
    (v : S → ZMod 2) (j : S) :
    circSubLinMap N S v j = v j +
      (if h₁ : j.1 + 1 ∈ S then v ⟨j.1 + 1, h₁⟩ else 0) +
      (if h₂ : j.1 + 2 ∈ S then v ⟨j.1 + 2, h₂⟩ else 0) := by rfl

private def circSubOffset (N : ℕ) (S : Finset (ZMod N)) (u : State N) : S → ZMod 2 :=
  fun j ↦
    (if j.1 + 1 ∈ S then 0 else InformationTheory.boolZModEquiv (u (j.1 + 1))) +
    (if j.1 + 2 ∈ S then 0 else InformationTheory.boolZModEquiv (u (j.1 + 2)))

private lemma boolZModEquiv_xor_two (a b c : Bool) :
    InformationTheory.boolZModEquiv (xor a (xor b c)) =
      InformationTheory.boolZModEquiv a + InformationTheory.boolZModEquiv b +
        InformationTheory.boolZModEquiv c := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma restrictDet_circStep_affine (N : ℕ) (S : Finset (ZMod N))
    (u : State N) (xS : S → Bool) :
    InformationTheory.piBoolZModEquiv S
        (InformationTheory.BinarySubstrate.restrictDet (circStep N) S u xS) =
      circSubLinMap N S (InformationTheory.piBoolZModEquiv S xS) + circSubOffset N S u := by
  ext j
  rw [InformationTheory.piBoolZModEquiv_def, Equiv.piCongrRight_apply, Pi.map_apply,
    InformationTheory.BinarySubstrate.restrictDet_apply, circStep_apply, boolZModEquiv_xor_two,
    InformationTheory.BinarySubstrate.extendSubState_of_mem S xS u j.2]
  simp only [Pi.add_apply, circSubLinMap_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    circSubOffset]
  by_cases h₁ : j.1 + 1 ∈ S <;> by_cases h₂ : j.1 + 2 ∈ S
  · simp only [h₁, h₂, ↓reduceDIte, ↓reduceIte,
      InformationTheory.BinarySubstrate.extendSubState_of_mem S xS u h₁,
      InformationTheory.BinarySubstrate.extendSubState_of_mem S xS u h₂]
    ring
  · simp only [h₁, h₂, ↓reduceDIte, ↓reduceIte,
      InformationTheory.BinarySubstrate.extendSubState_of_mem S xS u h₁,
      InformationTheory.BinarySubstrate.extendSubState_of_notMem S xS u h₂]
    ring
  · simp only [h₁, h₂, ↓reduceDIte, ↓reduceIte,
      InformationTheory.BinarySubstrate.extendSubState_of_notMem S xS u h₁,
      InformationTheory.BinarySubstrate.extendSubState_of_mem S xS u h₂]
    ring
  · simp only [h₁, h₂, ↓reduceDIte, ↓reduceIte,
      InformationTheory.BinarySubstrate.extendSubState_of_notMem S xS u h₁,
      InformationTheory.BinarySubstrate.extendSubState_of_notMem S xS u h₂]
    ring

private lemma add_one_ne_add_two_of_two_le {N : ℕ} (hN : 2 ≤ N) (z : ZMod N) :
    z + 1 ≠ z + 2 := by
  intro h
  have h12 : (1 : ZMod N) = 2 := add_left_cancel h
  have h10 : (1 : ZMod N) = 0 := by
    have hsub : (2 : ZMod N) - 1 = 1 - 1 := congrArg (fun x ↦ x - 1) h12.symm
    have h21 : (2 : ZMod N) - 1 = 1 := by ring
    rwa [h21, sub_self] at hsub
  have hN1 : N = 1 := (ZMod.one_eq_zero_iff).1 h10
  omega

/-- For $N \ge 2$, the local cut linear map `InformationTheory.cutLinearMap (circSubLinMap N S) θ j`
is nonzero if and only if unit `j` is damaged by `θ`. -/
theorem cutLinearMap_circSubLinMap_ne_zero_iff (N : ℕ) (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (θ : InformationTheory.SystemPartition (Finset.univ : Finset S))
    (j : S) :
    InformationTheory.cutLinearMap (circSubLinMap N S) θ j ≠ 0 ↔ isDamaged N S θ j := by
  rw [isDamaged_iff]
  constructor
  · intro hne
    obtain ⟨w, hw⟩ : ∃ w, InformationTheory.cutLinearMap (circSubLinMap N S) θ j w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LinearMap.ext hall)
    rw [InformationTheory.cutLinearMap_apply, circSubLinMap_apply] at hw
    have hj_not : j ∉ InformationTheory.unitCutSet θ j :=
      InformationTheory.notMem_unitCutSet_self θ j
    simp only [hj_not, ↓reduceDIte, zero_add] at hw
    by_cases h₁ : j.1 + 1 ∈ S
    · by_cases hc₁ : (⟨j.1 + 1, h₁⟩ : S) ∈ InformationTheory.unitCutSet θ j
      · exact ⟨⟨j.1 + 1, h₁⟩, Or.inl rfl, hc₁⟩
      · simp only [h₁, hc₁, ↓reduceDIte, zero_add] at hw
        by_cases h₂ : j.1 + 2 ∈ S
        · by_cases hc₂ : (⟨j.1 + 2, h₂⟩ : S) ∈ InformationTheory.unitCutSet θ j
          · exact ⟨⟨j.1 + 2, h₂⟩, Or.inr rfl, hc₂⟩
          · simp [h₂, hc₂] at hw
        · simp [h₂] at hw
    · simp only [h₁, ↓reduceDIte, zero_add] at hw
      by_cases h₂ : j.1 + 2 ∈ S
      · by_cases hc₂ : (⟨j.1 + 2, h₂⟩ : S) ∈ InformationTheory.unitCutSet θ j
        · exact ⟨⟨j.1 + 2, h₂⟩, Or.inr rfl, hc₂⟩
        · simp [h₂, hc₂] at hw
      · simp [h₂] at hw
  · rintro ⟨i, hi_eq, hi_cut⟩ hzero
    let w : InformationTheory.unitCutSet θ j → ZMod 2 := fun k ↦ if k = ⟨i, hi_cut⟩ then 1 else 0
    have hw0 := DFunLike.congr_fun hzero w
    rw [InformationTheory.cutLinearMap_apply, LinearMap.zero_apply, circSubLinMap_apply] at hw0
    have hj_not : j ∉ InformationTheory.unitCutSet θ j :=
      InformationTheory.notMem_unitCutSet_self θ j
    simp only [hj_not, ↓reduceDIte, zero_add] at hw0
    rcases hi_eq with hi1 | hi2
    · have h₁ : j.1 + 1 ∈ S := hi1 ▸ i.2
      have hi_sub : (⟨j.1 + 1, h₁⟩ : S) = i := Subtype.ext hi1.symm
      have hterm1 : (if h : (⟨j.1 + 1, h₁⟩ : S) ∈ InformationTheory.unitCutSet θ j then
          w ⟨⟨j.1 + 1, h₁⟩, h⟩ else 0) = 1 := by
        have hc : (⟨j.1 + 1, h₁⟩ : S) ∈ InformationTheory.unitCutSet θ j := hi_sub ▸ hi_cut
        rw [dite_eq_left hc]
        dsimp [w]
        rw [ite_eq_left (Subtype.ext hi_sub)]
      have hterm2 : (if h₂ : j.1 + 2 ∈ S then
          (if h : (⟨j.1 + 2, h₂⟩ : S) ∈ InformationTheory.unitCutSet θ j then
            w ⟨⟨j.1 + 2, h₂⟩, h⟩ else 0) else 0) = 0 := by
        split_ifs with h₂ hc₂
        · dsimp [w]
          refine ite_eq_right fun h_eq ↦ ?_
          have hval : j.1 + 2 = j.1 + 1 :=
            (congrArg (fun k : InformationTheory.unitCutSet θ j ↦ k.1.1) h_eq).trans hi1
          exact add_one_ne_add_two_of_two_le hN j.1 hval.symm
        · rfl
        · rfl
      rw [dite_eq_left h₁, hterm1, hterm2] at hw0
      exact absurd hw0 (by decide)
    · have h₂ : j.1 + 2 ∈ S := hi2 ▸ i.2
      have hi_sub : (⟨j.1 + 2, h₂⟩ : S) = i := Subtype.ext hi2.symm
      have hterm1 : (if h₁ : j.1 + 1 ∈ S then
          (if h : (⟨j.1 + 1, h₁⟩ : S) ∈ InformationTheory.unitCutSet θ j then
            w ⟨⟨j.1 + 1, h₁⟩, h⟩ else 0) else 0) = 0 := by
        split_ifs with h₁ hc₁
        · dsimp [w]
          refine ite_eq_right fun h_eq ↦ ?_
          have hval : j.1 + 1 = j.1 + 2 :=
            (congrArg (fun k : InformationTheory.unitCutSet θ j ↦ k.1.1) h_eq).trans hi2
          exact add_one_ne_add_two_of_two_le hN j.1 hval
        · rfl
        · rfl
      have hterm2 : (if h : (⟨j.1 + 2, h₂⟩ : S) ∈ InformationTheory.unitCutSet θ j then
          w ⟨⟨j.1 + 2, h₂⟩, h⟩ else 0) = 1 := by
        have hc : (⟨j.1 + 2, h₂⟩ : S) ∈ InformationTheory.unitCutSet θ j := hi_sub ▸ hi_cut
        rw [dite_eq_left hc]
        dsimp [w]
        rw [ite_eq_left (Subtype.ext hi_sub)]
      rw [hterm1, dite_eq_left h₂, hterm2, zero_add] at hw0
      exact absurd hw0 (by decide)

/-- Effect-side combinatorial reduction: for every $N \ge 2$, candidate subsystem `S`, background
`u`, state `s`, and directional partition `θ`, $\varphi_e(\theta) = \mathrm{dmg}(\theta)$. -/
theorem sysPhiEffect_circNet_sub (N : ℕ) (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (u s : State N)
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    InformationTheory.sysPhiEffect ((circNet N).condSubstrate S u) θ (fun j ↦ s j.1) =
      (damagedCount N S θ : ℝ) := by
  have hcond : (circNet N).condSubstrate S u =
      InformationTheory.BinarySubstrate.ofDeterministic
        (InformationTheory.BinarySubstrate.restrictDet (circStep N) S u) := by
    rw [circNet_def, InformationTheory.BinarySubstrate.condSubstrate_ofDeterministic]
  rw [hcond, InformationTheory.sysPhiEffect_ofDeterministic _ (circSubLinMap N S)
    (circSubOffset N S u) (restrictDet_circStep_affine N S u)]
  rw [damagedCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hd : isDamaged N S θ j
  · have hcut : InformationTheory.cutLinearMap (circSubLinMap N S) θ j ≠ 0 :=
      (cutLinearMap_circSubLinMap_ne_zero_iff N hN S θ j).2 hd
    have hpos : 1 ≤ (InformationTheory.unitCutSet θ j).card := by
      obtain ⟨i, _, hi⟩ := (isDamaged_iff N S θ j).1 hd
      exact Finset.card_pos.2 ⟨i, hi⟩
    rw [InformationTheory.finrank_ker_cutLinearMap_eq_sub_one_of_ne_zero _ θ j hcut,
      ite_eq_left hd, Nat.cast_one]
    have hsub : (InformationTheory.unitCutSet θ j).card -
        ((InformationTheory.unitCutSet θ j).card - 1) = 1 := by omega
    rw [hsub, Nat.cast_one]
  · have hcut : InformationTheory.cutLinearMap (circSubLinMap N S) θ j = 0 := by
      by_contra hne
      exact hd ((cutLinearMap_circSubLinMap_ne_zero_iff N hN S θ j).1 hne)
    rw [InformationTheory.finrank_ker_cutLinearMap_eq_card_of_eq_zero _ θ j hcut,
      Nat.sub_self, Nat.cast_zero, ite_eq_right hd, Nat.cast_zero]

/-- Universal upper bound $\varphi(\theta) \le \mathrm{dmg}(\theta)$ on every subsystem `S`. -/
theorem sysPhiPart_circNet_sub_le_damagedCount (N : ℕ) (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (u s : State N)
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ (fun j ↦ s j.1) ≤
      (damagedCount N S θ : ℝ) := by
  rw [InformationTheory.sysPhiPart_def, ← sysPhiEffect_circNet_sub N hN S u s θ]
  exact min_le_left _ _

/-! ### 3. Bijectivity Criteria and Damage Reduction -/

/-- When $N \ge 3$ and $3 \nmid N$, the full-cycle operator `circSubLinMap N Finset.univ` is
bijective. -/
theorem circSubLinMap_bijective_univ (N : ℕ) [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N)) :
    Function.Bijective (circSubLinMap N Finset.univ) := by
  let e : (↥(Finset.univ : Finset (ZMod N)) → ZMod 2) ≃ (ZMod N → ZMod 2) :=
    { toFun := fun v z ↦ v ⟨z, Finset.mem_univ z⟩
      invFun := fun w j ↦ w j.1
      left_inv := fun v ↦ rfl
      right_inv := fun w ↦ rfl }
  have hcomm : e ∘ circSubLinMap N Finset.univ = circLinMap N ∘ e := by
    ext v z
    simp [e, circSubLinMap_apply, circLinMap_apply]
  have hbij_step : Function.Bijective (circStep N) := (circStep_bijective_iff hN).2 h3
  let eb := InformationTheory.piBoolZModEquiv (ZMod N)
  have hcomm_step : eb ∘ circStep N = circLinMap N ∘ eb := by
    ext s z
    exact congrFun (circStep_linear N s) z
  have hbij_lin : Function.Bijective (circLinMap N) := by
    rw [← eb.bijective.of_comp_iff, ← hcomm_step, eb.bijective.of_comp_iff']
    exact hbij_step
  rw [← e.bijective.of_comp_iff', hcomm, e.bijective.of_comp_iff]
  exact hbij_lin

/-- When `S` omits two adjacent units `g, g + 1 ∈ ZMod N` (for instance, any contiguous arc of
length at most $N - 2$), `circSubLinMap N S` is bijective for every $N \ge 1$. -/
theorem circSubLinMap_bijective_of_two_adj_notMem (N : ℕ) [NeZero N]
    (S : Finset (ZMod N)) (hgap : ∃ g : ZMod N, g ∉ S ∧ g + 1 ∉ S) :
    Function.Bijective (circSubLinMap N S) := by
  rw [← Finite.injective_iff_bijective, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  obtain ⟨g, hg0, hg1⟩ := hgap
  let w : ZMod N → ZMod 2 := fun z ↦ if hz : z ∈ S then v ⟨z, hz⟩ else 0
  have hw_ker : ∀ z ∈ S, w z + w (z + 1) + w (z + 2) = 0 := by
    intro z hz
    have hcoord := congrFun hv ⟨z, hz⟩
    simp only [circSubLinMap_apply, Pi.zero_apply] at hcoord
    dsimp [w]
    rw [dite_eq_left hz]
    exact hcoord
  have hw_g0 : w g = 0 := dite_eq_right hg0
  have hw_g1 : w (g + 1) = 0 := dite_eq_right hg1
  have hw_back : ∀ k : ℕ, w (g - (k : ZMod N)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hw_g0
      · by_cases hm : g - (1 : ZMod N) ∈ S
        · have hrel := hw_ker (g - 1) hm
          have h1 : g - (1 : ZMod N) + 1 = g := sub_add_cancel g 1
          have h2 : g - (1 : ZMod N) + 2 = g + 1 := by ring
          rw [h1, h2, hw_g0, hw_g1, add_zero, add_zero] at hrel
          simpa using hrel
        · simp [w, hm]
      · by_cases hm : g - ((k + 2 : ℕ) : ZMod N) ∈ S
        · have hrel := hw_ker (g - ((k + 2 : ℕ) : ZMod N)) hm
          have h1 : g - ((k + 2 : ℕ) : ZMod N) + 1 = g - ((k + 1 : ℕ) : ZMod N) := by
            push_cast; ring
          have h2 : g - ((k + 2 : ℕ) : ZMod N) + 2 = g - (k : ZMod N) := by
            push_cast; ring
          rw [h1, h2, ih (k + 1) (by omega), ih k (by omega), add_zero, add_zero] at hrel
          exact hrel
        · dsimp [w]
          exact dite_eq_right hm
  ext j
  have hj_eq : g - (((g - j.1).val : ℕ) : ZMod N) = j.1 := by
    rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  have hwj := hw_back (g - j.1).val
  rw [hj_eq] at hwj
  dsimp [w] at hwj
  rw [ite_eq_left j.2] at hwj
  exact hwj

private lemma sysPhi_eq_mul_dmgVal_of_sysPhiPart_eq {N : ℕ}
    (sub : InformationTheory.BinarySubstrate (ZMod N)) (u : ZMod N → Bool)
    (S : Finset (ZMod N)) (s : ZMod N → Bool) {c : ℝ} (hc : 0 < c)
    (hpart : ∀ θ : InformationTheory.SystemPartition (Finset.univ : Finset S),
      0 < θ.cutCount →
      InformationTheory.sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.1) =
        c * (damagedCount N S θ : ℝ)) :
    InformationTheory.sysPhi sub u S s = c * (dmgVal N S : ℝ) := by
  rw [InformationTheory.sysPhi_def, dmgVal_def]
  split_ifs with hS
  · dsimp only
    let valid := Finset.univ.filter
      (fun θ : InformationTheory.SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
    have hvalid : valid.Nonempty := by
      obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_sub hS
      exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
    let f₁ : InformationTheory.SystemPartition (Finset.univ : Finset S) → ℝ :=
      fun θ ↦ InformationTheory.sysPhiPart (sub.condSubstrate S u) θ (fun j ↦ s j.1) /
        (θ.cutCount : ℝ)
    let f₂ : InformationTheory.SystemPartition (Finset.univ : Finset S) → ℝ :=
      fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)
    have hf_eq : ∀ θ ∈ valid, f₁ θ = c * f₂ θ := by
      intro θ hθ
      dsimp [f₁, f₂]
      rw [hpart θ (Finset.mem_filter.1 hθ).2, mul_div_assoc]
    have hmin_eq : valid.inf' hvalid f₁ = c * valid.inf' hvalid f₂ := by
      refine le_antisymm ?_ ?_
      · obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := Finset.exists_mem_eq_inf' hvalid f₂
        calc valid.inf' hvalid f₁
            ≤ f₁ θ₂ := Finset.inf'_le f₁ hθ₂_mem
          _ = c * f₂ θ₂ := hf_eq θ₂ hθ₂_mem
          _ = c * valid.inf' hvalid f₂ := by rw [hθ₂_eq]
      · obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := Finset.exists_mem_eq_inf' hvalid f₁
        calc c * valid.inf' hvalid f₂
            ≤ c * f₂ θ₁ := mul_le_mul_of_nonneg_left (Finset.inf'_le f₂ hθ₁_mem) hc.le
          _ = f₁ θ₁ := (hf_eq θ₁ hθ₁_mem).symm
          _ = valid.inf' hvalid f₁ := hθ₁_eq.symm
    let argMin₁ := valid.filter fun θ ↦ f₁ θ = valid.inf' hvalid f₁
    let argMin₂ := valid.filter fun θ ↦ f₂ θ = valid.inf' hvalid f₂
    have harg_eq : argMin₁ = argMin₂ := by
      ext θ
      simp only [argMin₁, argMin₂, Finset.mem_filter]
      refine ⟨fun ⟨hθ, h1⟩ ↦ ⟨hθ, ?_⟩, fun ⟨hθ, h2⟩ ↦ ⟨hθ, ?_⟩⟩
      · rw [hf_eq θ hθ, hmin_eq] at h1
        exact mul_left_cancel₀ hc.ne' h1
      · rw [hf_eq θ hθ, hmin_eq, h2]
    have hargMin₁ : argMin₁.Nonempty := by
      obtain ⟨θs, hθs_mem, hθs_eq⟩ := Finset.exists_mem_eq_inf' hvalid f₁
      exact ⟨θs, Finset.mem_filter.2 ⟨hθs_mem, hθs_eq.symm⟩⟩
    have hargMin₂ : argMin₂.Nonempty := harg_eq ▸ hargMin₁
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun θ hθ ↦ ?_
      have hθ₂ : θ ∈ argMin₂ := harg_eq ▸ hθ
      have hθ_pos : 0 < θ.cutCount := (Finset.mem_filter.1 (Finset.mem_filter.1 hθ).1).2
      rw [hpart θ hθ_pos]
      have hle_nat : damagedCount N S θ ≤ argMin₂.sup' hargMin₂ (fun ϑ ↦ damagedCount N S ϑ) :=
        Finset.le_sup' (f := fun ϑ ↦ damagedCount N S ϑ) hθ₂
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hle_nat) hc.le
    · obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ :=
        Finset.exists_mem_eq_sup' hargMin₂ (fun ϑ ↦ damagedCount N S ϑ)
      have hθ₁_mem : θ₂ ∈ argMin₁ := harg_eq ▸ hθ₂_mem
      have hθ₂_pos : 0 < θ₂.cutCount := (Finset.mem_filter.1 (Finset.mem_filter.1 hθ₂_mem).1).2
      calc c * ((argMin₂.sup' hargMin₂ (fun ϑ ↦ damagedCount N S ϑ) : ℕ) : ℝ)
          = c * (damagedCount N S θ₂ : ℝ) := by rw [← hθ₂_eq]
        _ = InformationTheory.sysPhiPart (sub.condSubstrate S u) θ₂ (fun j ↦ s j.1) :=
          (hpart θ₂ hθ₂_pos).symm
        _ ≤ argMin₁.sup' hargMin₁
              (fun ϑ ↦ InformationTheory.sysPhiPart (sub.condSubstrate S u) ϑ (fun j ↦ s j.1)) :=
          Finset.le_sup'
            (f := fun ϑ ↦ InformationTheory.sysPhiPart (sub.condSubstrate S u) ϑ (fun j ↦ s j.1))
            hθ₁_mem
  · simp

/-- Whenever the principal submatrix `circSubLinMap N S` is bijective, `sysPhiPart` equals
`damagedCount N S θ` for every state `s`, background `u`, and partition `θ`. -/
theorem sysPhiPart_circNet_sub_of_bijective (N : ℕ) (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (hbij : Function.Bijective (circSubLinMap N S))
    (u s : State N) (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ (fun j ↦ s j.1) =
      (damagedCount N S θ : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := circSubLinMap N S
  let b := circSubOffset N S u
  let F := InformationTheory.BinarySubstrate.restrictDet (circStep N) S u
  let sS : S → Bool := fun j ↦ s j.1
  have hcond : (circNet N).condSubstrate S u =
      InformationTheory.BinarySubstrate.ofDeterministic F := by
    rw [circNet_def, InformationTheory.BinarySubstrate.condSubstrate_ofDeterministic]
  have hF : ∀ x, InformationTheory.piBoolZModEquiv S (F x) =
      T (InformationTheory.piBoolZModEquiv S x) + b :=
    restrictDet_circStep_affine N S u
  have hkerT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2 hbij.injective
  have hfinrankT : Module.finrank (ZMod 2) (LinearMap.ker T) = 0 := by
    rw [hkerT, finrank_bot]
  have hex_pre : ∃ x : S → Bool, F x = sS := by
    obtain ⟨v, hv⟩ := hbij.surjective (InformationTheory.piBoolZModEquiv S sS - b)
    refine ⟨(InformationTheory.piBoolZModEquiv S).symm v, ?_⟩
    apply (InformationTheory.piBoolZModEquiv S).injective
    rw [hF, (InformationTheory.piBoolZModEquiv S).apply_symm_apply, hv, sub_add_cancel]
  let eT : (S → ZMod 2) ≃ₗ[ZMod 2] (S → ZMod 2) := LinearEquiv.ofBijective T hbij
  have heT_apply : ∀ w : S → ZMod 2, eT w = T w := fun _ ↦ rfl
  let U := InformationTheory.uncutUnits T θ
  let eKer : LinearMap.ker (InformationTheory.uncutLinearMap T θ) ≃ₗ[ZMod 2]
      ({j : S // j ∉ U} → ZMod 2) :=
    { toFun := fun v k ↦ eT v.1 k.1
      invFun := fun y ↦
        ⟨eT.symm (fun j ↦ if hj : j ∈ U then 0 else y ⟨j, hj⟩), by
          rw [LinearMap.mem_ker]
          ext ⟨j, hj⟩
          rw [InformationTheory.uncutLinearMap_apply, ← heT_apply, eT.apply_symm_apply,
            dite_eq_left hj, Pi.zero_apply]⟩
      left_inv := fun v ↦ by
        ext j
        dsimp only
        have hvec : (fun i ↦ if hi : i ∈ U then 0 else eT v.1 i) = eT v.1 := by
          ext i
          by_cases hi : i ∈ U
          · have h0 := congrFun (LinearMap.mem_ker.1 v.2) ⟨i, hi⟩
            rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply, ← heT_apply] at h0
            rw [dite_eq_left hi]
            exact h0.symm
          · rw [dite_eq_right hi]
        rw [hvec, eT.symm_apply_apply]
      right_inv := fun y ↦ by
        ext ⟨j, hj⟩
        dsimp only
        rw [eT.apply_symm_apply, dite_eq_right hj]
      map_add' := fun v₁ v₂ ↦ by
        ext k
        simp
      map_smul' := fun c v ↦ by
        ext k
        simp }
  have huncut_ker : Module.finrank (ZMod 2)
      (LinearMap.ker (InformationTheory.uncutLinearMap T θ)) = damagedCount N S θ := by
    rw [LinearEquiv.finrank_eq eKer, Module.finrank_pi, Fintype.card_subtype, damagedCount_def]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U,
      InformationTheory.mem_uncutUnits_iff]
    exact cutLinearMap_circSubLinMap_ne_zero_iff N hN S θ j
  have hcause : InformationTheory.sysPhiCause ((circNet N).condSubstrate S u) θ sS =
      (damagedCount N S θ : ℝ) := by
    rw [hcond, InformationTheory.sysPhiCause_ofDeterministic F T b hF θ sS hex_pre,
      hfinrankT, huncut_ker]
    simp
  rw [InformationTheory.sysPhiPart_def, sysPhiEffect_circNet_sub N hN S u s θ, hcause, min_self]

/-- Whenever `circSubLinMap N S` is bijective, `sysPhi (circNet N) u S s` equals `dmgVal N S`. -/
theorem sysPhi_circNet_sub_of_bijective (N : ℕ) (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (hbij : Function.Bijective (circSubLinMap N S))
    (u s : State N) :
    InformationTheory.sysPhi (circNet N) u S s = (dmgVal N S : ℝ) := by
  have h := sysPhi_eq_mul_dmgVal_of_sysPhiPart_eq (circNet N) u S s (by norm_num : (0 : ℝ) < 1)
    fun θ _ ↦ by
      rw [one_mul]
      exact sysPhiPart_circNet_sub_of_bijective N hN S hbij u s θ
  rwa [one_mul] at h

/-! ### 4. Damage Reduction on the Full Cycle (`prop:damage`) and Competitors (`prop:competitor`) -/

/-- Partition-level damage reduction (`prop:damage`): for $N \ge 3$ with $3 \nmid N$, every
background `u`, every state `s`, and every directional partition `θ` of the full cycle,
$\varphi(\theta) = \mathrm{dmg}(\theta)$. -/
theorem sysPhiPart_circNet_univ (N : ℕ) [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (u s : State N)
    (θ : InformationTheory.SystemPartition
      (Finset.univ : Finset (Finset.univ : Finset (ZMod N)))) :
    InformationTheory.sysPhiPart ((circNet N).condSubstrate Finset.univ u) θ (fun j ↦ s j.1) =
      (damagedCount N Finset.univ θ : ℝ) :=
  sysPhiPart_circNet_sub_of_bijective N (by omega) Finset.univ
    (circSubLinMap_bijective_univ N hN h3) u s θ

/-- System-level damage reduction (`prop:damage`): for $N \ge 3$ with $3 \nmid N$, every
background `u`, and every state `s` (including `allOnes N`),
$\varphi_s(\mathscr{A}_N, s) = \mathrm{dmgval}(\mathbb{Z}/N\mathbb{Z})$. -/
theorem sysPhi_circNet_univ (N : ℕ) [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (u s : State N) :
    InformationTheory.sysPhi (circNet N) u Finset.univ s = (dmgVal N Finset.univ : ℝ) :=
  sysPhi_circNet_sub_of_bijective N (by omega) Finset.univ
    (circSubLinMap_bijective_univ N hN h3) u s

/-- Partition-level damage reduction on any subsystem `S` omitting two adjacent units `g, g + 1`. -/
theorem sysPhiPart_circNet_sub_of_two_adj_notMem (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (hgap : ∃ g : ZMod N, g ∉ S ∧ g + 1 ∉ S)
    (u s : State N) (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) :
    InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ (fun j ↦ s j.1) =
      (damagedCount N S θ : ℝ) :=
  sysPhiPart_circNet_sub_of_bijective N hN S
    (circSubLinMap_bijective_of_two_adj_notMem N S hgap) u s θ

/-- System-level damage reduction on any subsystem `S` omitting two adjacent units `g, g + 1`
(for which $\mathrm{corank}(C_S) = 0$). -/
theorem sysPhi_circNet_sub_of_two_adj_notMem (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (S : Finset (ZMod N)) (hgap : ∃ g : ZMod N, g ∉ S ∧ g + 1 ∉ S)
    (u s : State N) :
    InformationTheory.sysPhi (circNet N) u S s = (dmgVal N S : ℝ) :=
  sysPhi_circNet_sub_of_bijective N hN S
    (circSubLinMap_bijective_of_two_adj_notMem N S hgap) u s

/-! ### 5. Counterexamples to the Rescaled Competitor Identity (`prop:competitor`) -/

private def cycle4Next {N : ℕ} {S : Finset (ZMod N)} (f : S → S) (x : S) : Finset S :=
  {x, f x, f (f x), f (f (f x))}

private lemma exists_boundary_of_four_cycle {N : ℕ} {S : Finset (ZMod N)}
    (f : S → S) (hcover : ∀ x y : S, y ∈ cycle4Next f x)
    {B : Finset S} {x y : S} (hx : x ∈ B) (hy : y ∉ B) :
    ∃ j ∈ B, f j ∉ B := by
  have hy_mem := hcover x y
  simp only [cycle4Next, Finset.mem_insert, Finset.mem_singleton] at hy_mem
  rcases hy_mem with rfl | rfl | rfl | rfl
  · exact absurd hx hy
  · exact ⟨x, hx, hy⟩
  · by_cases h1 : f x ∈ B
    · exact ⟨f x, h1, hy⟩
    · exact ⟨x, hx, h1⟩
  · by_cases h1 : f x ∈ B
    · by_cases h2 : f (f x) ∈ B
      · exact ⟨f (f x), h2, hy⟩
      · exact ⟨f x, h1, h2⟩
    · exact ⟨x, hx, h1⟩

private lemma one_le_damagedCount_of_four_cycle {N : ℕ} {S : Finset (ZMod N)}
    (f : S → S) (hf_live : ∀ j : S, f j ∈ liveInputs N S j)
    (hcover : ∀ x y : S, y ∈ cycle4Next f x)
    (θ : InformationTheory.SystemPartition (Finset.univ : Finset S)) (hpos : 0 < θ.cutCount) :
    1 ≤ damagedCount N S θ := by
  by_contra hlt
  have hzero : damagedCount N S θ = 0 := by omega
  rw [damagedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  have hnot_cut : ∀ j : S, f j ∉ InformationTheory.unitCutSet θ j := by
    intro j hfc
    apply hzero (Finset.mem_univ j)
    rw [isDamaged_def]
    exact ⟨f j, Finset.mem_inter.2 ⟨hf_live j, hfc⟩⟩
  rw [InformationTheory.SystemPartition.cutCount_def] at hpos
  obtain ⟨p, hp_parts, hp_pos⟩ := Finset.sum_pos_iff.1 hpos
  have hcut_ne : (θ.cutSet p).Nonempty :=
    Finset.card_pos.1 (Nat.pos_of_mul_pos_left hp_pos)
  obtain ⟨x, hx_cut⟩ := hcut_ne
  cases hm : θ.mode p
  · rw [InformationTheory.SystemPartition.cutSet_inputs θ hm] at hx_cut
    obtain ⟨_, hx_not_p⟩ := Finset.mem_sdiff.1 hx_cut
    obtain ⟨y, hy_p⟩ := θ.part.nonempty_of_mem_parts hp_parts
    obtain ⟨j, hj_p, hfj_not_p⟩ := exists_boundary_of_four_cycle f hcover hy_p hx_not_p
    have hblk : θ.blockOf ⟨j, Finset.mem_univ j⟩ = p := θ.blockOf_eq_of_mem hp_parts hj_p
    apply hnot_cut j
    rw [InformationTheory.unitCutSet_def, hblk,
      InformationTheory.SystemPartition.cutSet_inputs θ hm]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hfj_not_p⟩
  · rw [InformationTheory.SystemPartition.cutSet_outputs θ hm] at hx_cut
    obtain ⟨q, hq_erase, hxq⟩ := Finset.mem_biUnion.1 hx_cut
    obtain ⟨hq_ne, hq_parts⟩ := Finset.mem_erase.1 hq_erase
    have hmq_or : θ.mode q = .outputs ∨ θ.mode q = .both := by
      cases hmq : θ.mode q <;> rw [hmq] at hxq <;> simp at hxq
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hx_q : x ∈ q := by
      rcases hmq_or with hmq | hmq <;> rw [hmq] at hxq <;> exact hxq
    obtain ⟨y, hy_p⟩ := θ.part.nonempty_of_mem_parts hp_parts
    have hy_not_q : y ∉ q := fun hy_q ↦
      hq_ne (θ.part.eq_of_mem_parts hq_parts hp_parts hy_q hy_p)
    obtain ⟨j, hj_q, hfj_not_q⟩ := exists_boundary_of_four_cycle f hcover hx_q hy_not_q
    have hblk : θ.blockOf ⟨j, Finset.mem_univ j⟩ = q := θ.blockOf_eq_of_mem hq_parts hj_q
    rcases hmq_or with hmq | hmq
    · let r := θ.blockOf ⟨f j, Finset.mem_univ (f j)⟩
      have hr_parts : r ∈ θ.part.parts := θ.blockOf_mem_parts ⟨f j, Finset.mem_univ (f j)⟩
      have hfj_r : f j ∈ r := θ.mem_blockOf ⟨f j, Finset.mem_univ (f j)⟩
      have hr_ne_q : r ≠ q := fun hrq ↦ hfj_not_q (hrq ▸ hfj_r)
      cases hmr : θ.mode r
      · have hj_not_r : j ∉ r := fun hj_r ↦
          hr_ne_q (θ.part.eq_of_mem_parts hr_parts hq_parts hj_r hj_q)
        obtain ⟨j', hj'_r, hfj'_not_r⟩ := exists_boundary_of_four_cycle f hcover hfj_r hj_not_r
        have hblk' : θ.blockOf ⟨j', Finset.mem_univ j'⟩ = r := θ.blockOf_eq_of_mem hr_parts hj'_r
        apply hnot_cut j'
        rw [InformationTheory.unitCutSet_def, hblk',
          InformationTheory.SystemPartition.cutSet_inputs θ hmr]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hfj'_not_r⟩
      · apply hnot_cut j
        rw [InformationTheory.unitCutSet_def, hblk,
          InformationTheory.SystemPartition.cutSet_outputs θ hmq]
        exact Finset.mem_biUnion.2
          ⟨r, Finset.mem_erase.2 ⟨hr_ne_q, hr_parts⟩, by rw [hmr]; exact hfj_r⟩
      · apply hnot_cut j
        rw [InformationTheory.unitCutSet_def, hblk,
          InformationTheory.SystemPartition.cutSet_outputs θ hmq]
        exact Finset.mem_biUnion.2
          ⟨r, Finset.mem_erase.2 ⟨hr_ne_q, hr_parts⟩, by rw [hmr]; exact hfj_r⟩
    · apply hnot_cut j
      rw [InformationTheory.unitCutSet_def, hblk,
        InformationTheory.SystemPartition.cutSet_both θ hmq]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hfj_not_q⟩
  · rw [InformationTheory.SystemPartition.cutSet_both θ hm] at hx_cut
    obtain ⟨_, hx_not_p⟩ := Finset.mem_sdiff.1 hx_cut
    obtain ⟨y, hy_p⟩ := θ.part.nonempty_of_mem_parts hp_parts
    obtain ⟨j, hj_p, hfj_not_p⟩ := exists_boundary_of_four_cycle f hcover hy_p hx_not_p
    have hblk : θ.blockOf ⟨j, Finset.mem_univ j⟩ = p := θ.blockOf_eq_of_mem hp_parts hj_p
    apply hnot_cut j
    rw [InformationTheory.unitCutSet_def, hblk,
      InformationTheory.SystemPartition.cutSet_both θ hm]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hfj_not_p⟩

private lemma one_le_dmgVal_of_four_cycle {N : ℕ} {S : Finset (ZMod N)}
    (hS : 2 ≤ S.card) (f : S → S) (hf_live : ∀ j : S, f j ∈ liveInputs N S j)
    (hcover : ∀ x y : S, y ∈ cycle4Next f x) :
    1 ≤ dmgVal N S := by
  rw [dmgVal_def, dite_eq_left hS]
  dsimp only
  let valid := Finset.univ.filter
    (fun θ : InformationTheory.SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
  have hvalid : valid.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := exists_pos_cutCount_sub hS
    exact ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀⟩⟩
  obtain ⟨θs, hθs_mem, hθs_eq⟩ :=
    Finset.exists_mem_eq_inf' hvalid fun θ ↦ (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ)
  have hθs_pos : 0 < θs.cutCount := (Finset.mem_filter.1 hθs_mem).2
  have hθs_arg : θs ∈ valid.filter fun θ ↦
      (damagedCount N S θ : ℝ) / (θ.cutCount : ℝ) =
        valid.inf' hvalid fun ϑ ↦ (damagedCount N S ϑ : ℝ) / (ϑ.cutCount : ℝ) :=
    Finset.mem_filter.2 ⟨hθs_mem, hθs_eq.symm⟩
  exact le_trans (one_le_damagedCount_of_four_cycle f hf_live hcover θs hθs_pos)
    (Finset.le_sup' (f := fun θ ↦ damagedCount N S θ) hθs_arg)

private lemma sysPhi_eq_zero_of_zero_witness {N : ℕ}
    {S : Finset (ZMod N)} (hS : 2 ≤ S.card) (u s : State N)
    (θ₀ : InformationTheory.SystemPartition (Finset.univ : Finset S))
    (hθ₀_pos : 0 < θ₀.cutCount)
    (hθ₀_zero : InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ₀
      (fun j ↦ s j.1) = 0) :
    InformationTheory.sysPhi (circNet N) u S s = 0 := by
  rw [InformationTheory.sysPhi_def, dite_eq_left hS]
  dsimp only
  let valid := Finset.univ.filter
    (fun θ : InformationTheory.SystemPartition (Finset.univ : Finset S) ↦ 0 < θ.cutCount)
  have hvalid : valid.Nonempty :=
    ⟨θ₀, Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀_pos⟩⟩
  let ratio : InformationTheory.SystemPartition (Finset.univ : Finset S) → ℝ :=
    fun θ ↦ InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ (fun j ↦ s j.1) /
      (θ.cutCount : ℝ)
  have hmin_zero : valid.inf' hvalid ratio = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun θ _ ↦
      div_nonneg (InformationTheory.sysPhiPart_nonneg _ θ _) (Nat.cast_nonneg _))
    calc valid.inf' hvalid ratio
        ≤ ratio θ₀ := Finset.inf'_le ratio (Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀_pos⟩)
      _ = 0 := by simp [ratio, hθ₀_zero]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun θ hθ ↦ ?_
    obtain ⟨hθ_valid, hθ_eq⟩ := Finset.mem_filter.1 hθ
    have hθ_pos : (0 : ℝ) < θ.cutCount := Nat.cast_pos.2 (Finset.mem_filter.1 hθ_valid).2
    rw [hmin_zero, div_eq_zero_iff] at hθ_eq
    rcases hθ_eq with hpart | hcast
    · exact le_of_eq hpart
    · exact absurd hcast hθ_pos.ne'
  · have hθ₀_arg : θ₀ ∈ valid.filter fun θ ↦ ratio θ = valid.inf' hvalid ratio :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ θ₀, hθ₀_pos⟩,
        (by simp [ratio, hθ₀_zero] : ratio θ₀ = 0).trans hmin_zero.symm⟩
    calc (0 : ℝ)
        = InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ₀ (fun j ↦ s j.1) :=
          hθ₀_zero.symm
      _ ≤ (valid.filter fun θ ↦ ratio θ = valid.inf' hvalid ratio).sup' _
            (fun θ ↦ InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ
              (fun j ↦ s j.1)) :=
          Finset.le_sup'
            (f := fun θ ↦ InformationTheory.sysPhiPart ((circNet N).condSubstrate S u) θ
              (fun j ↦ s j.1))
            hθ₀_arg

private lemma unitCutSet_ofTwoBlocks_right_empty {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset V} (hP : P ⊆ (Finset.univ : Finset V)) (hPne : P.Nonempty)
    (hPcne : ((Finset.univ : Finset V) \ P).Nonempty)
    {j : V} (hj : j ∈ (Finset.univ : Finset V) \ P) :
    InformationTheory.unitCutSet
      (InformationTheory.SystemPartition.ofTwoBlocks hP hPne hPcne .inputs .outputs) j = ∅ := by
  set θ := InformationTheory.SystemPartition.ofTwoBlocks hP hPne hPcne .inputs .outputs
  have hmem : (Finset.univ : Finset V) \ P ∈ θ.part.parts := by
    rw [InformationTheory.SystemPartition.ofTwoBlocks_def]
    simp
  have hblk : θ.blockOf ⟨j, Finset.mem_univ j⟩ = (Finset.univ : Finset V) \ P :=
    θ.blockOf_eq_of_mem hmem hj
  rw [InformationTheory.unitCutSet_def, hblk]
  have hmode : θ.mode ((Finset.univ : Finset V) \ P) = .outputs :=
    InformationTheory.SystemPartition.ofTwoBlocks_mode_right hP hPne hPcne .inputs .outputs
  rw [InformationTheory.SystemPartition.cutSet_outputs θ hmode]
  have hne : P ≠ (Finset.univ : Finset V) \ P := by
    intro h
    obtain ⟨x, hx⟩ := hPne
    exact (Finset.mem_sdiff.1 (h ▸ hx)).2 hx
  have herase : θ.part.parts.erase ((Finset.univ : Finset V) \ P) = {P} := by
    rw [InformationTheory.SystemPartition.ofTwoBlocks_def, Finset.pair_comm,
      Finset.erase_insert (Finset.notMem_singleton.2 hne.symm)]
  rw [herase, Finset.singleton_biUnion,
    InformationTheory.SystemPartition.ofTwoBlocks_mode_left]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc x = (x + y) + y := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

/-- Concrete counterexample to the rescaled competitor formula in `prop:competitor` for $N = 6$
($3 \mid 6$) and the nonempty proper subsystem
$S = \{0, 1, 3, 4\} \subsetneq \mathbb{Z}/6\mathbb{Z}$ at the all-ones state:
$\varphi_s(S, \mathbf{1}) = 0 < 2^{-\mathrm{corank}(C_S)} \cdot \mathrm{dmgval}(S)$. -/
theorem prop_competitor_counterexample_mod_three :
    let S : Finset (ZMod 6) := {0, 1, 3, 4}
    S.Nonempty ∧ S ≠ Finset.univ ∧
      InformationTheory.sysPhi (circNet 6) (allOnes 6) S (allOnes 6) <
        (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker (circSubLinMap 6 S)) *
          (dmgVal 6 S : ℝ) := by
  intro S
  refine ⟨by decide, by decide, ?_⟩
  let f : S → S := fun x ↦
    if x.1 = 0 then ⟨1, by decide⟩
    else if x.1 = 1 then ⟨3, by decide⟩
    else if x.1 = 3 then ⟨4, by decide⟩
    else ⟨0, by decide⟩
  have hf_live : ∀ j : S, f j ∈ liveInputs 6 S j := fun j ↦ by fin_cases j <;> decide
  have hcover : ∀ x y : S, y ∈ cycle4Next f x :=
    fun x y ↦ by fin_cases x <;> fin_cases y <;> decide
  have hdmg_ge : 1 ≤ dmgVal 6 S := one_le_dmgVal_of_four_cycle (by decide) f hf_live hcover
  let j₀ : S := ⟨0, by decide⟩
  let P : Finset S := {j₀}
  have hPcne : ((Finset.univ : Finset S) \ P).Nonempty := ⟨⟨1, by decide⟩, by decide⟩
  let θ₀ := InformationTheory.SystemPartition.ofTwoBlocks
    (S := (Finset.univ : Finset S)) (Finset.subset_univ P) (Finset.singleton_nonempty j₀)
    hPcne .inputs .outputs
  have hθ₀_pos : 0 < θ₀.cutCount := by
    rw [InformationTheory.SystemPartition.cutCount_ofTwoBlocks_inputs_outputs]
    decide
  have hθ₀_zero : InformationTheory.sysPhiPart ((circNet 6).condSubstrate S (allOnes 6)) θ₀
      (fun j ↦ allOnes 6 j.1) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let T := circSubLinMap 6 S
    let b := circSubOffset 6 S (allOnes 6)
    let F := InformationTheory.BinarySubstrate.restrictDet (circStep 6) S (allOnes 6)
    let sS : S → Bool := fun j ↦ allOnes 6 j.1
    have hcond : (circNet 6).condSubstrate S (allOnes 6) =
        InformationTheory.BinarySubstrate.ofDeterministic F := by
      rw [circNet_def, InformationTheory.BinarySubstrate.condSubstrate_ofDeterministic]
    have hF : ∀ x, InformationTheory.piBoolZModEquiv S (F x) =
        T (InformationTheory.piBoolZModEquiv S x) + b :=
      restrictDet_circStep_affine 6 S (allOnes 6)
    have hex_pre : ∃ x : S → Bool, F x = sS :=
      ⟨fun _ ↦ true, by ext j; fin_cases j <;> decide⟩
    have hker_le : LinearMap.ker (InformationTheory.uncutLinearMap T θ₀) ≤ LinearMap.ker T := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have huncut_comp : ∀ j : S, j ≠ j₀ → j ∈ InformationTheory.uncutUnits T θ₀ := by
        intro j hj
        rw [InformationTheory.mem_uncutUnits_iff]
        refine LinearMap.ext fun w ↦ ?_
        rw [InformationTheory.cutLinearMap_apply, LinearMap.zero_apply]
        have hcut_eq : InformationTheory.unitCutSet θ₀ j = ∅ :=
          unitCutSet_ofTwoBlocks_right_empty (Finset.subset_univ P)
            (Finset.singleton_nonempty j₀) hPcne (by simp [P, hj])
        have hw0 : (fun i ↦ if h : i ∈ InformationTheory.unitCutSet θ₀ j then w ⟨i, h⟩ else 0) =
            (0 : S → ZMod 2) := by
          ext i
          simp [hcut_eq]
        rw [hw0, map_zero, Pi.zero_apply]
      have eq1 : v ⟨1, by decide⟩ + v ⟨3, by decide⟩ = 0 := by
        have h := congrFun hv ⟨⟨1, by decide⟩, huncut_comp ⟨1, by decide⟩ (by decide)⟩
        rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply] at h
        dsimp [T] at h
        rw [circSubLinMap_apply, dite_eq_right (by decide : ¬ ((1 : ZMod 6) + 1 ∈ S)),
          dite_eq_left (by decide : (1 : ZMod 6) + 2 ∈ S), add_zero] at h
        have h12 : (⟨(1 : ZMod 6) + 2, by decide⟩ : S) = ⟨3, by decide⟩ := by decide
        rwa [h12] at h
      have eq3 : v ⟨3, by decide⟩ + v ⟨4, by decide⟩ = 0 := by
        have h := congrFun hv ⟨⟨3, by decide⟩, huncut_comp ⟨3, by decide⟩ (by decide)⟩
        rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply] at h
        dsimp [T] at h
        rw [circSubLinMap_apply, dite_eq_left (by decide : (3 : ZMod 6) + 1 ∈ S),
          dite_eq_right (by decide : ¬ ((3 : ZMod 6) + 2 ∈ S)), add_zero] at h
        have h31 : (⟨(3 : ZMod 6) + 1, by decide⟩ : S) = ⟨4, by decide⟩ := by decide
        rwa [h31] at h
      have eq4 : v ⟨4, by decide⟩ + v ⟨0, by decide⟩ = 0 := by
        have h := congrFun hv ⟨⟨4, by decide⟩, huncut_comp ⟨4, by decide⟩ (by decide)⟩
        rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply] at h
        dsimp [T] at h
        rw [circSubLinMap_apply, dite_eq_right (by decide : ¬ ((4 : ZMod 6) + 1 ∈ S)),
          dite_eq_left (by decide : (4 : ZMod 6) + 2 ∈ S), add_zero] at h
        have h42 : (⟨(4 : ZMod 6) + 2, by decide⟩ : S) = ⟨0, by decide⟩ := by decide
        rwa [h42] at h
      ext j
      fin_cases j
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_left (by decide : (0 : ZMod 6) + 1 ∈ S),
          dite_eq_right (by decide : ¬ ((0 : ZMod 6) + 2 ∈ S))]
        have h40 : v ⟨4, by decide⟩ = v ⟨0, by decide⟩ := zmod2_eq_of_add_eq_zero eq4
        have h34 : v ⟨3, by decide⟩ = v ⟨4, by decide⟩ := zmod2_eq_of_add_eq_zero eq3
        have h13 : v ⟨1, by decide⟩ = v ⟨3, by decide⟩ := zmod2_eq_of_add_eq_zero eq1
        have h01 : v ⟨0, by decide⟩ = v ⟨1, by decide⟩ :=
          h40.symm.trans (h34.symm.trans h13.symm)
        have h0_eq : (⟨(0 : ZMod 6) + 1, by decide⟩ : S) = ⟨1, by decide⟩ := by decide
        rw [h0_eq, ← h01, add_zero, zmod2_add_self]
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_right (by decide : ¬ ((1 : ZMod 6) + 1 ∈ S)),
          dite_eq_left (by decide : (1 : ZMod 6) + 2 ∈ S)]
        have h12_eq : (⟨(1 : ZMod 6) + 2, by decide⟩ : S) = ⟨3, by decide⟩ := by decide
        rw [h12_eq, add_zero]
        exact eq1
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_left (by decide : (3 : ZMod 6) + 1 ∈ S),
          dite_eq_right (by decide : ¬ ((3 : ZMod 6) + 2 ∈ S))]
        have h31_eq : (⟨(3 : ZMod 6) + 1, by decide⟩ : S) = ⟨4, by decide⟩ := by decide
        rw [h31_eq, add_zero]
        exact eq3
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_right (by decide : ¬ ((4 : ZMod 6) + 1 ∈ S)),
          dite_eq_left (by decide : (4 : ZMod 6) + 2 ∈ S)]
        have h42_eq : (⟨(4 : ZMod 6) + 2, by decide⟩ : S) = ⟨0, by decide⟩ := by decide
        rw [h42_eq, add_zero]
        exact eq4
    have hfin_le : Module.finrank (ZMod 2)
        (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) ≤
          Module.finrank (ZMod 2) (LinearMap.ker T) :=
      Submodule.finrank_mono hker_le
    have hcause : InformationTheory.sysPhiCause ((circNet 6).condSubstrate S (allOnes 6)) θ₀ sS =
        0 := by
      rw [hcond, InformationTheory.sysPhiCause_ofDeterministic F T b hF θ₀ sS hex_pre]
      have hsub_zero : (Module.finrank (ZMod 2)
          (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) : ℝ) -
            (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ) ≤ 0 := by
        have : (Module.finrank (ZMod 2)
            (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) : ℝ) ≤
              (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ) := Nat.cast_le.2 hfin_le
        linarith
      have hnonneg := InformationTheory.sysPhiCause_nonneg
        ((circNet 6).condSubstrate S (allOnes 6)) θ₀ sS
      rw [hcond, InformationTheory.sysPhiCause_ofDeterministic F T b hF θ₀ sS hex_pre] at hnonneg
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) :=
        pow_pos (by norm_num) _
      have hle_zero : (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) *
          ((Module.finrank (ZMod 2)
            (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) : ℝ) -
              (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_pos.le hsub_zero
      linarith
    have hnonneg_part :=
      InformationTheory.sysPhiPart_nonneg ((circNet 6).condSubstrate S (allOnes 6)) θ₀ sS
    rw [InformationTheory.sysPhiPart_def] at hnonneg_part ⊢
    exact le_antisymm (le_trans (min_le_right _ _) (le_of_eq hcause)) hnonneg_part
  have hsysPhi_zero : InformationTheory.sysPhi (circNet 6) (allOnes 6) S (allOnes 6) = 0 :=
    sysPhi_eq_zero_of_zero_witness (by decide) (allOnes 6) (allOnes 6) θ₀ hθ₀_pos hθ₀_zero
  rw [hsysPhi_zero]
  refine mul_pos (pow_pos (by norm_num) _) ?_
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hdmg_ge)

/-- Concrete counterexample to the rescaled competitor formula in `prop:competitor` even when
$3 \nmid N$: for $N = 5$ and $S = \{1, 2, 3, 4\} \subsetneq \mathbb{Z}/5\mathbb{Z}$ at the
all-ones state, $\varphi_s(S, \mathbf{1}) = 0 < 2^{-\mathrm{corank}(C_S)} \cdot
\mathrm{dmgval}(S)$. -/
theorem prop_competitor_counterexample_not_dvd_three :
    let S : Finset (ZMod 5) := {1, 2, 3, 4}
    ¬ (3 ∣ 5) ∧ S.Nonempty ∧ S ≠ Finset.univ ∧
      InformationTheory.sysPhi (circNet 5) (allOnes 5) S (allOnes 5) <
        (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker (circSubLinMap 5 S)) *
          (dmgVal 5 S : ℝ) := by
  intro S
  refine ⟨by decide, by decide, by decide, ?_⟩
  let f : S → S := fun x ↦
    if x.1 = 1 then ⟨2, by decide⟩
    else if x.1 = 2 then ⟨3, by decide⟩
    else if x.1 = 3 then ⟨4, by decide⟩
    else ⟨1, by decide⟩
  have hf_live : ∀ j : S, f j ∈ liveInputs 5 S j := fun j ↦ by fin_cases j <;> decide
  have hcover : ∀ x y : S, y ∈ cycle4Next f x :=
    fun x y ↦ by fin_cases x <;> fin_cases y <;> decide
  have hdmg_ge : 1 ≤ dmgVal 5 S := one_le_dmgVal_of_four_cycle (by decide) f hf_live hcover
  let j₀ : S := ⟨4, by decide⟩
  let P : Finset S := {j₀}
  have hPcne : ((Finset.univ : Finset S) \ P).Nonempty := ⟨⟨1, by decide⟩, by decide⟩
  let θ₀ := InformationTheory.SystemPartition.ofTwoBlocks
    (S := (Finset.univ : Finset S)) (Finset.subset_univ P) (Finset.singleton_nonempty j₀)
    hPcne .inputs .outputs
  have hθ₀_pos : 0 < θ₀.cutCount := by
    rw [InformationTheory.SystemPartition.cutCount_ofTwoBlocks_inputs_outputs]
    decide
  have hθ₀_zero : InformationTheory.sysPhiPart ((circNet 5).condSubstrate S (allOnes 5)) θ₀
      (fun j ↦ allOnes 5 j.1) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let T := circSubLinMap 5 S
    let b := circSubOffset 5 S (allOnes 5)
    let F := InformationTheory.BinarySubstrate.restrictDet (circStep 5) S (allOnes 5)
    let sS : S → Bool := fun j ↦ allOnes 5 j.1
    have hcond : (circNet 5).condSubstrate S (allOnes 5) =
        InformationTheory.BinarySubstrate.ofDeterministic F := by
      rw [circNet_def, InformationTheory.BinarySubstrate.condSubstrate_ofDeterministic]
    have hF : ∀ x, InformationTheory.piBoolZModEquiv S (F x) =
        T (InformationTheory.piBoolZModEquiv S x) + b :=
      restrictDet_circStep_affine 5 S (allOnes 5)
    have hex_pre : ∃ x : S → Bool, F x = sS :=
      ⟨fun _ ↦ true, by ext j; fin_cases j <;> decide⟩
    have hker_le : LinearMap.ker (InformationTheory.uncutLinearMap T θ₀) ≤ LinearMap.ker T := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have huncut_comp : ∀ j : S, j ≠ j₀ → j ∈ InformationTheory.uncutUnits T θ₀ := by
        intro j hj
        rw [InformationTheory.mem_uncutUnits_iff]
        refine LinearMap.ext fun w ↦ ?_
        rw [InformationTheory.cutLinearMap_apply, LinearMap.zero_apply]
        have hcut_eq : InformationTheory.unitCutSet θ₀ j = ∅ :=
          unitCutSet_ofTwoBlocks_right_empty (Finset.subset_univ P)
            (Finset.singleton_nonempty j₀) hPcne (by simp [P, hj])
        have hw0 : (fun i ↦ if h : i ∈ InformationTheory.unitCutSet θ₀ j then w ⟨i, h⟩ else 0) =
            (0 : S → ZMod 2) := by
          ext i
          simp [hcut_eq]
        rw [hw0, map_zero, Pi.zero_apply]
      have eq1 : v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ = 0 := by
        have h := congrFun hv ⟨⟨1, by decide⟩, huncut_comp ⟨1, by decide⟩ (by decide)⟩
        rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply] at h
        dsimp [T] at h
        rw [circSubLinMap_apply, dite_eq_left (by decide : (1 : ZMod 5) + 1 ∈ S),
          dite_eq_left (by decide : (1 : ZMod 5) + 2 ∈ S)] at h
        have h11 : (⟨(1 : ZMod 5) + 1, by decide⟩ : S) = ⟨2, by decide⟩ := by decide
        have h12 : (⟨(1 : ZMod 5) + 2, by decide⟩ : S) = ⟨3, by decide⟩ := by decide
        rwa [h11, h12] at h
      have eq2 : v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩ = 0 := by
        have h := congrFun hv ⟨⟨2, by decide⟩, huncut_comp ⟨2, by decide⟩ (by decide)⟩
        rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply] at h
        dsimp [T] at h
        rw [circSubLinMap_apply, dite_eq_left (by decide : (2 : ZMod 5) + 1 ∈ S),
          dite_eq_left (by decide : (2 : ZMod 5) + 2 ∈ S)] at h
        have h21 : (⟨(2 : ZMod 5) + 1, by decide⟩ : S) = ⟨3, by decide⟩ := by decide
        have h22 : (⟨(2 : ZMod 5) + 2, by decide⟩ : S) = ⟨4, by decide⟩ := by decide
        rwa [h21, h22] at h
      have eq3 : v ⟨3, by decide⟩ + v ⟨4, by decide⟩ = 0 := by
        have h := congrFun hv ⟨⟨3, by decide⟩, huncut_comp ⟨3, by decide⟩ (by decide)⟩
        rw [InformationTheory.uncutLinearMap_apply, Pi.zero_apply] at h
        dsimp [T] at h
        rw [circSubLinMap_apply, dite_eq_left (by decide : (3 : ZMod 5) + 1 ∈ S),
          dite_eq_right (by decide : ¬ ((3 : ZMod 5) + 2 ∈ S))] at h
        have h31 : (⟨(3 : ZMod 5) + 1, by decide⟩ : S) = ⟨4, by decide⟩ := by decide
        rw [h31, add_zero] at h
        exact h
      ext j
      fin_cases j
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_left (by decide : (1 : ZMod 5) + 1 ∈ S),
          dite_eq_left (by decide : (1 : ZMod 5) + 2 ∈ S)]
        have h11 : (⟨(1 : ZMod 5) + 1, by decide⟩ : S) = ⟨2, by decide⟩ := by decide
        have h12 : (⟨(1 : ZMod 5) + 2, by decide⟩ : S) = ⟨3, by decide⟩ := by decide
        rw [h11, h12]
        exact eq1
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_left (by decide : (2 : ZMod 5) + 1 ∈ S),
          dite_eq_left (by decide : (2 : ZMod 5) + 2 ∈ S)]
        have h21 : (⟨(2 : ZMod 5) + 1, by decide⟩ : S) = ⟨3, by decide⟩ := by decide
        have h22 : (⟨(2 : ZMod 5) + 2, by decide⟩ : S) = ⟨4, by decide⟩ := by decide
        rw [h21, h22]
        exact eq2
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_left (by decide : (3 : ZMod 5) + 1 ∈ S),
          dite_eq_right (by decide : ¬ ((3 : ZMod 5) + 2 ∈ S))]
        have h31 : (⟨(3 : ZMod 5) + 1, by decide⟩ : S) = ⟨4, by decide⟩ := by decide
        rw [h31, add_zero]
        exact eq3
      · dsimp [T]
        rw [circSubLinMap_apply, dite_eq_right (by decide : ¬ ((4 : ZMod 5) + 1 ∈ S)),
          dite_eq_left (by decide : (4 : ZMod 5) + 2 ∈ S)]
        have h42 : (⟨(4 : ZMod 5) + 2, by decide⟩ : S) = ⟨1, by decide⟩ := by decide
        rw [h42, add_zero]
        have h34 : v ⟨3, by decide⟩ = v ⟨4, by decide⟩ := zmod2_eq_of_add_eq_zero eq3
        have h2_zero : v ⟨2, by decide⟩ = 0 := by
          have h2' := eq2
          rw [h34, add_assoc, zmod2_add_self, add_zero] at h2'
          exact h2'
        have h13 : v ⟨1, by decide⟩ = v ⟨3, by decide⟩ := by
          have h1' := eq1
          rw [h2_zero, add_zero] at h1'
          exact zmod2_eq_of_add_eq_zero h1'
        rw [h13, h34, zmod2_add_self]
    have hfin_le : Module.finrank (ZMod 2)
        (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) ≤
          Module.finrank (ZMod 2) (LinearMap.ker T) :=
      Submodule.finrank_mono hker_le
    have hcause : InformationTheory.sysPhiCause ((circNet 5).condSubstrate S (allOnes 5)) θ₀ sS =
        0 := by
      rw [hcond, InformationTheory.sysPhiCause_ofDeterministic F T b hF θ₀ sS hex_pre]
      have hsub_zero : (Module.finrank (ZMod 2)
          (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) : ℝ) -
            (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ) ≤ 0 := by
        have : (Module.finrank (ZMod 2)
            (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) : ℝ) ≤
              (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ) := Nat.cast_le.2 hfin_le
        linarith
      have hnonneg := InformationTheory.sysPhiCause_nonneg
        ((circNet 5).condSubstrate S (allOnes 5)) θ₀ sS
      rw [hcond, InformationTheory.sysPhiCause_ofDeterministic F T b hF θ₀ sS hex_pre] at hnonneg
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) :=
        pow_pos (by norm_num) _
      have hle_zero : (1 / 2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) *
          ((Module.finrank (ZMod 2)
            (LinearMap.ker (InformationTheory.uncutLinearMap T θ₀)) : ℝ) -
              (Module.finrank (ZMod 2) (LinearMap.ker T) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_pos.le hsub_zero
      linarith
    have hnonneg_part :=
      InformationTheory.sysPhiPart_nonneg ((circNet 5).condSubstrate S (allOnes 5)) θ₀ sS
    rw [InformationTheory.sysPhiPart_def] at hnonneg_part ⊢
    exact le_antisymm (le_trans (min_le_right _ _) (le_of_eq hcause)) hnonneg_part
  have hsysPhi_zero : InformationTheory.sysPhi (circNet 5) (allOnes 5) S (allOnes 5) = 0 :=
    sysPhi_eq_zero_of_zero_witness (by decide) (allOnes 5) (allOnes 5) θ₀ hθ₀_pos hθ₀_zero
  rw [hsysPhi_zero]
  refine mul_pos (pow_pos (by norm_num) _) ?_
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hdmg_ge)

end Papers.arxiv_2610_02219
