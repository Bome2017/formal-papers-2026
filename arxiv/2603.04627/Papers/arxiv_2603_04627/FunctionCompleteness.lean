module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_04627.FunctionBases

/-!
# Completeness of Function Base Spaces

Formalization of Theorem 5.10 (`\label{UnfCmplThm}`, lines 821–834) of Earnest Akofor,
*Completeness of topological spaces: An induction-free review* (`arXiv:2603.04627v1`,
`Completeness.tex`), together with the counterexample
`natBoolOverlapBase` showing why partition bases are required, verified under standard Lean axioms.

## Main declarations

- **Counterexample for general `lsb`-spaces (`natBoolOverlapBase`)**:
  `BaseSpace.natBoolOverlapBase`, `BaseSpace.isBasis_natBoolOverlapBase`,
  `BaseSpace.isLocallySymmetric_natBoolOverlapBase`, `BaseSpace.isComplete_natBoolOverlapBase`,
  `BaseSpace.not_isLocallySymmetric_homUniformGradedBase_natBoolOverlap`,
  `BaseSpace.not_isComplete_homUniformGradedBase_natBoolOverlap`.
- **Completeness of $\tau_{uc|_{\mathcal{Z}}}$ and $\tau_{uc}$**:
  `BaseSpace.isComplete_homUniformOnGradedBase`, `BaseSpace.isComplete_homUniformGradedBase`,
  `BaseSpace.isComplete_homUniformGradedBase_cantor`.
- **Constant maps, Hausdorff closedness, and converse**:
  `BaseSpace.constMap`, `BaseSpace.constUniform`, `BaseSpace.continuous_constMap_pi`,
  `BaseSpace.isUniformMap_constUniform`, `BaseSpace.continuous_constUniform`,
  `BaseSpace.isClosed_constRange_pi`, `BaseSpace.isClosed_constRange_uniformSpaceFn`,
  `BaseSpace.isComplete_of_homUniformGradedBase`, `BaseSpace.isComplete_iff_homUniformGradedBase`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`,
  lines 821–834): `isComplete_homUniformGradedBase`, `isComplete_homUniformOnGradedBase`,
  `isClosed_constRange_pi`, `isClosed_constRange_uniformSpaceFn`,
  `isComplete_of_homUniformGradedBase`, `isComplete_iff_homUniformGradedBase`.

## Formalization notes

- In `\label{UnfCmplThm}` (line 822), completeness and local symmetry of
  `(X^Y, \tau_{uc}, \mathcal{B})` fail for general complete Hausdorff `lsb`-spaces
  (`natBoolOverlapBase`, `not_isLocallySymmetric_homUniformGradedBase_natBoolOverlap`,
  `not_isComplete_homUniformGradedBase_natBoolOverlap`), and hold sharply when `\mathcal{B}_X` is a
  partition base (`IsPartitionBase`, with `[Nonempty Y]` for the converse).
-/

public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology

universe u v

namespace BaseSpace

section FunctionSpaceCompleteness

variable {Y X : Type u} {E : Type v}

/-- Graded base on discrete `ℕ × Bool` witnessing that completeness and local symmetry of
`(X^Y, τ_{uc})` fail for general complete Hausdorff `lsb`-spaces. -/
def natBoolOverlapBase : GradedBase (ℕ × Bool) ℕ :=
  GradedBase.ofBasis
    (fun k ↦ match k with
      | 0 => ({Set.univ} : Set (Set (ℕ × Bool))) ∪
          Set.range (fun n : ℕ ↦ ({(n, false)} : Set (ℕ × Bool)))
      | 1 => Set.range (fun n : ℕ ↦ Prod.fst ⁻¹' ({n} : Set ℕ))
      | m + 2 => {({(m, false)} : Set (ℕ × Bool)), ({(m, true)} : Set (ℕ × Bool)),
          (Prod.fst ⁻¹' ({m} : Set ℕ))ᶜ})
    (fun _ _ _ ↦ isOpen_discrete _)
    (fun k p ↦ match k with
      | 0 => ⟨Set.univ, Or.inl rfl, trivial⟩
      | 1 => ⟨Prod.fst ⁻¹' ({p.1} : Set ℕ), ⟨p.1, rfl⟩, rfl⟩
      | m + 2 => by
        by_cases hpm : p.1 = m
        · cases hb : p.2
          · exact ⟨{(m, false)}, Or.inl rfl, by ext <;> simp [hpm, hb]⟩
          · exact ⟨{(m, true)}, Or.inr (Or.inl rfl), by ext <;> simp [hpm, hb]⟩
        · exact ⟨(Prod.fst ⁻¹' ({m} : Set ℕ))ᶜ, Or.inr (Or.inr rfl), hpm⟩)
    (fun p _ hpO _ ↦ by
      cases hb : p.2
      · exact ⟨p.1 + 2, {(p.1, false)}, Or.inl rfl, by ext <;> simp [hb],
          Set.singleton_subset_iff.mpr (by rwa [show (p.1, false) = p from by ext <;> simp [hb]])⟩
      · exact ⟨p.1 + 2, {(p.1, true)}, Or.inr (Or.inl rfl), by ext <;> simp [hb],
          Set.singleton_subset_iff.mpr (by rwa [show (p.1, true) = p from by ext <;> simp [hb]])⟩)

private lemma mem_natBoolOverlapBase_cover_zero {s : Set (ℕ × Bool)} :
    s ∈ natBoolOverlapBase.cover 0 ↔
      s = Set.univ ∨ ∃ n : ℕ, ({(n, false)} : Set (ℕ × Bool)) = s := by
  exact Iff.rfl

private lemma mem_natBoolOverlapBase_cover_one {s : Set (ℕ × Bool)} :
    s ∈ natBoolOverlapBase.cover 1 ↔ ∃ n : ℕ, Prod.fst ⁻¹' ({n} : Set ℕ) = s := by
  exact Iff.rfl

private lemma mem_natBoolOverlapBase_cover_succ2 {m : ℕ} {s : Set (ℕ × Bool)} :
    s ∈ natBoolOverlapBase.cover (m + 2) ↔
      s = {(m, false)} ∨ s = {(m, true)} ∨ s = (Prod.fst ⁻¹' ({m} : Set ℕ))ᶜ := by
  exact Iff.rfl

/-- `natBoolOverlapBase` is a topological basis for discrete `ℕ × Bool`. -/
theorem isBasis_natBoolOverlapBase : natBoolOverlapBase.IsBasis :=
  GradedBase.isBasis_ofBasis _ _ _ _

/-- `natBoolOverlapBase` is locally symmetric (`lsb`-space). -/
theorem isLocallySymmetric_natBoolOverlapBase : natBoolOverlapBase.IsLocallySymmetric :=
  GradedBase.isLocallySymmetric_of_discreteTopology natBoolOverlapBase

/-- `natBoolOverlapBase` is complete (every Cauchy net is eventually constant). -/
theorem isComplete_natBoolOverlapBase : natBoolOverlapBase.IsComplete := by
  intro u hu
  rw [GradedBase.isCauchy_iff_approaches_self] at hu
  obtain ⟨i₀, hi₀⟩ := hu 1 ⟨fun i ↦ Prod.fst ⁻¹' ({(u.toFun i).1} : Set ℕ),
    fun i ↦ mem_natBoolOverlapBase_cover_one.mpr ⟨(u.toFun i).1, rfl⟩,
    fun _ ↦ rfl⟩
  obtain ⟨i₁, hi₁, _⟩ := u.directed.directed i₀ i₀
  obtain ⟨i₂, hi₂⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hi₀ i₁ hi₁)
  let m : ℕ := (u.toFun i₁).1
  obtain ⟨j₀, hj₀⟩ := hu (m + 2)
    ⟨fun i ↦ if (u.toFun i).1 = m then {(u.toFun i)} else (Prod.fst ⁻¹' ({m} : Set ℕ))ᶜ,
      fun i ↦ by
        by_cases him : (u.toFun i).1 = m <;> simp only [him, ↓reduceIte]
        · cases hb : (u.toFun i).2
          · exact mem_natBoolOverlapBase_cover_succ2.mpr
              (Or.inl (by have heq : u.toFun i = (m, false) := Prod.ext him hb; rw [heq]))
          · exact mem_natBoolOverlapBase_cover_succ2.mpr
              (Or.inr (Or.inl (by have heq : u.toFun i = (m, true) := Prod.ext him hb; rw [heq])))
        · exact mem_natBoolOverlapBase_cover_succ2.mpr (Or.inr (Or.inr rfl)),
      fun i ↦ by by_cases him : (u.toFun i).1 = m <;> simp [him]⟩
  obtain ⟨j₁, hj₁₂, hj₁₀⟩ := u.directed.directed i₂ j₀
  obtain ⟨j₂, hj₂⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₁ hj₁₀)
  have hj₁m : (u.toFun j₁).1 = m := hi₂ j₁ hj₁₂
  refine ⟨u.toFun j₁, DirectedNet.tendsto_iff.mpr fun U hU ↦ ⟨j₂, fun i hi ↦ ?_⟩⟩
  have hmem := hj₂ i hi
  simp only [hj₁m, ↓reduceIte, Set.mem_singleton_iff] at hmem
  exact hmem ▸ mem_of_mem_nhds hU

/-- Erratum witness for `\label{UnfCmplThm}` (local symmetry): although `natBoolOverlapBase` is a
complete Hausdorff `lsb`-space, `homUniformGradedBase natBoolOverlapBase` is not locally
symmetric on `ℕ → ℕ × Bool`. -/
theorem not_isLocallySymmetric_homUniformGradedBase_natBoolOverlap :
    ¬ (homUniformGradedBase (Y := ℕ) natBoolOverlapBase).IsLocallySymmetric := by
  intro hlsb
  let f : UniformSpaceFn (Y := ℕ) natBoolOverlapBase :=
    WithTopology.toTopology _ (fun n ↦ (n, true))
  let g : ℕ → UniformSpaceFn (Y := ℕ) natBoolOverlapBase := fun k ↦
    WithTopology.toTopology _ (fun n ↦ if n = k then (k, false) else (n, true))
  let u := DirectedNet.ofSeq g
  have hu_tend : u.Tendsto f := by
    rw [tendsto_uniformSpaceFn_iff, tendstoUniformlyBase_iff]
    intro k O hO
    cases k with
    | zero =>
      refine ⟨ULift.up 0, fun i _ n ↦ ?_⟩
      rcases mem_natBoolOverlapBase_cover_zero.mp (hO n).1 with hOeq | ⟨m, hOeq⟩
      · rw [hOeq]; trivial
      · have hmem : (n, true) ∈ ({(m, false)} : Set (ℕ × Bool)) := hOeq ▸ (hO n).2
        simp at hmem
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨ULift.up 0, fun i _ n ↦ ?_⟩
        obtain ⟨m, hOeq⟩ := mem_natBoolOverlapBase_cover_one.mp (hO n).1
        have hnm : n = m := by
          simpa using (hOeq ▸ (hO n).2 : (n, true) ∈ Prod.fst ⁻¹' ({m} : Set ℕ))
        rw [← hOeq]
        change (if n = i.down then (i.down, false) else (n, true)).1 = m
        by_cases hni : n = i.down <;> simp only [hni, ↓reduceIte]
        · exact hni ▸ hnm
        · exact hnm
      | succ m =>
        refine ⟨ULift.up (m + 1), fun i hi n ↦ ?_⟩
        have hge : m + 1 ≤ i.down := hi
        rcases mem_natBoolOverlapBase_cover_succ2.mp (hO n).1 with hOeq | hOeq | hOeq
        · have hm : (n, true) ∈ ({(m, false)} : Set (ℕ × Bool)) := hOeq ▸ (hO n).2
          simp at hm
        · have hm : (n, true) ∈ ({(m, true)} : Set (ℕ × Bool)) := hOeq ▸ (hO n).2
          have hnm : n = m := by simpa using hm
          have hne : n ≠ i.down := by omega
          rw [hOeq]
          change (if n = i.down then (i.down, false) else (n, true)) ∈
            ({(m, true)} : Set (ℕ × Bool))
          simp only [hne, ↓reduceIte]; rw [hnm]; rfl
        · have hm : (n, true) ∈ (Prod.fst ⁻¹' ({m} : Set ℕ))ᶜ := hOeq ▸ (hO n).2
          have hnm : n ≠ m := by simpa using hm
          rw [hOeq]
          change (if n = i.down then (i.down, false) else (n, true)).1 ≠ m
          by_cases hni : n = i.down <;> simp only [hni, ↓reduceIte]
          · exact hni ▸ hnm
          · exact hnm
  have hf_app_u := hlsb f
    ((homUniformGradedBase natBoolOverlapBase).approaches_const_iff_tendsto u f |>.mpr hu_tend)
  rw [GradedBase.const_approaches_iff] at hf_app_u
  let P_fun : u.index → ℕ → Set (ℕ × Bool) := fun i n ↦
    if n = i.down then {(i.down, false)} else Set.univ
  let P : GradedBase.HomogeneousSelection (homUniformGradedBase natBoolOverlapBase) 0 u :=
    { toFun := fun i ↦ WithTopology.toTopology _ '' homTube Set.univ (P_fun i)
      mem_cover := fun i ↦ mem_homUniformGradedBase_cover_iff.mpr ⟨P_fun i, fun n ↦ by
        by_cases hni : n = i.down <;> simp only [P_fun, hni, ↓reduceIte]
        · exact mem_natBoolOverlapBase_cover_zero.mpr (Or.inr ⟨i.down, rfl⟩)
        · exact mem_natBoolOverlapBase_cover_zero.mpr (Or.inl rfl), rfl⟩
      mem_toFun := fun i ↦ by
        rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
        intro n _
        by_cases hni : n = i.down <;> simp only [P_fun, hni, ↓reduceIte]
        · change (if i.down = i.down then (i.down, false) else (i.down, true)) ∈
            ({(i.down, false)} : Set (ℕ × Bool))
          simp only [↓reduceIte]; rfl
        · trivial }
  obtain ⟨i₀, hi₀⟩ := hf_app_u 0 P
  have hmem := hi₀ i₀ (Nat.le_refl i₀.down)
  change f ∈ WithTopology.toTopology (homUniformTopology natBoolOverlapBase) ''
    homTube Set.univ (P_fun i₀) at hmem
  rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
  have hbad := hmem i₀.down trivial
  simp [P_fun, f] at hbad

/-- Erratum witness for `\label{UnfCmplThm}` (completeness): `homUniformGradedBase
natBoolOverlapBase` is not complete on `ℕ → ℕ × Bool`. -/
theorem not_isComplete_homUniformGradedBase_natBoolOverlap :
    ¬ (homUniformGradedBase (Y := ℕ) natBoolOverlapBase).IsComplete := by
  let g : ℕ → UniformSpaceFn (Y := ℕ) natBoolOverlapBase := fun k ↦
    WithTopology.toTopology _ (fun n ↦ if n ≤ k then (n, false) else (n, true))
  let u := DirectedNet.ofSeq g
  have hu_cauchy : (homUniformGradedBase natBoolOverlapBase).IsCauchy u := by
    rw [GradedBase.isCauchy_iff_approaches_self]
    intro k O
    cases k with
    | zero =>
      refine ⟨ULift.up 0, fun j _ ↦ ?_⟩
      obtain ⟨P, hP, hOeq⟩ := mem_homUniformGradedBase_cover_iff.mp (O.mem_cover j)
      have hj_mem : WithTopology.ofTopology (u.toFun j) ∈ homTube Set.univ P := by
        have hm := O.mem_toFun j
        rwa [hOeq, WithTopology.image_toTopology, Set.mem_preimage] at hm
      refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up j.down, fun i hi ↦ ?_⟩
      rw [hOeq, WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
      intro n _
      rcases mem_natBoolOverlapBase_cover_zero.mp (hP n) with hPn | ⟨m, hPn⟩
      · rw [hPn]; trivial
      · have hm : (if n ≤ j.down then (n, false) else (n, true)) ∈
            ({(m, false)} : Set (ℕ × Bool)) :=
          hPn ▸ (mem_homTube_iff.mp hj_mem n trivial)
        by_cases hnj : n ≤ j.down <;> simp only [hnj, ↓reduceIte] at hm
        · obtain ⟨rfl, _⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp hm)
          have hni : n ≤ i.down := Nat.le_trans hnj hi
          rw [← hPn]
          change (if n ≤ i.down then (n, false) else (n, true)) ∈ ({(n, false)} : Set (ℕ × Bool))
          simp only [hni, ↓reduceIte]; rfl
        · simp at hm
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨ULift.up 0, fun j _ ↦ ?_⟩
        obtain ⟨P, hP, hOeq⟩ := mem_homUniformGradedBase_cover_iff.mp (O.mem_cover j)
        have hj_mem : WithTopology.ofTopology (u.toFun j) ∈ homTube Set.univ P := by
          have hm := O.mem_toFun j
          rwa [hOeq, WithTopology.image_toTopology, Set.mem_preimage] at hm
        refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up 0, fun i _ ↦ ?_⟩
        rw [hOeq, WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
        intro n _
        obtain ⟨m, hPn⟩ := mem_natBoolOverlapBase_cover_one.mp (hP n)
        have hm : (if n ≤ j.down then (n, false) else (n, true)).1 = m := by
          have hj_n : WithTopology.ofTopology (u.toFun j) n ∈ Prod.fst ⁻¹' {m} :=
            hPn ▸ (mem_homTube_iff.mp hj_mem n trivial)
          exact hj_n
        have hnm : n = m := by
          by_cases hnj : n ≤ j.down <;> simp only [hnj, ↓reduceIte] at hm <;> exact hm
        rw [← hPn]
        dsimp [u, g]
        change (if n ≤ i.down then (n, false) else (n, true)).1 = m
        by_cases hni : n ≤ i.down <;> simp only [hni, ↓reduceIte] <;> exact hnm
      | succ m =>
        refine ⟨ULift.up m, fun j hj ↦ ?_⟩
        obtain ⟨P, hP, hOeq⟩ := mem_homUniformGradedBase_cover_iff.mp (O.mem_cover j)
        have hj_mem : WithTopology.ofTopology (u.toFun j) ∈ homTube Set.univ P := by
          have hm := O.mem_toFun j
          rwa [hOeq, WithTopology.image_toTopology, Set.mem_preimage] at hm
        refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up m, fun i hi ↦ ?_⟩
        rw [hOeq, WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
        intro n _
        have hmj : m ≤ j.down := hj
        have hmi : m ≤ i.down := hi
        rcases mem_natBoolOverlapBase_cover_succ2.mp (hP n) with hPn | hPn | hPn
        · have hm : (if n ≤ j.down then (n, false) else (n, true)) ∈
              ({(m, false)} : Set (ℕ × Bool)) :=
            hPn ▸ (mem_homTube_iff.mp hj_mem n trivial)
          by_cases hnj : n ≤ j.down <;> simp only [hnj, ↓reduceIte] at hm
          · obtain ⟨rfl, _⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp hm)
            rw [hPn]
            change (if n ≤ i.down then (n, false) else (n, true)) ∈ ({(n, false)} : Set (ℕ × Bool))
            simp only [hmi, ↓reduceIte]; rfl
          · simp at hm
        · have hm : (if n ≤ j.down then (n, false) else (n, true)) ∈
              ({(m, true)} : Set (ℕ × Bool)) :=
            hPn ▸ (mem_homTube_iff.mp hj_mem n trivial)
          by_cases hnj : n ≤ j.down <;> simp only [hnj, ↓reduceIte] at hm
          · simp at hm
          · obtain ⟨rfl, _⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp hm)
            exact absurd hmj hnj
        · have hm : ¬ ((if n ≤ j.down then (n, false) else (n, true)).1 = m) := by
            have hj_n : WithTopology.ofTopology (u.toFun j) n ∈ (Prod.fst ⁻¹' ({m} : Set ℕ))ᶜ :=
              hPn ▸ (mem_homTube_iff.mp hj_mem n trivial)
            exact hj_n
          have hnm : n ≠ m := by
            by_cases hnj : n ≤ j.down <;> simp only [hnj, ↓reduceIte] at hm <;> exact hm
          rw [hPn]
          dsimp [u, g]
          change (if n ≤ i.down then (n, false) else (n, true)).1 ≠ m
          by_cases hni : n ≤ i.down <;> simp only [hni, ↓reduceIte] <;> exact hnm
  intro hcomp
  obtain ⟨f, hf_tend⟩ := hcomp u hu_cauchy
  have hpt : ∀ n : ℕ, WithTopology.ofTopology f n = (n, false) := fun n ↦ by
    have hpt_tend := tendsto_evalUniform natBoolOverlapBase hf_tend n
    have hconst : (u.comp (evalUniform natBoolOverlapBase n)).Tendsto (n, false) := by
      rw [DirectedNet.tendsto_iff]
      refine fun U hU ↦ ⟨ULift.up n, fun i hi ↦ ?_⟩
      have hni : n ≤ i.down := hi
      have hu_i : (u.comp (evalUniform natBoolOverlapBase n)).toFun i = (n, false) := by
        change evalUniform natBoolOverlapBase n (g i.down) = (n, false)
        rw [evalUniform_apply]
        change (if n ≤ i.down then (n, false) else (n, true)) = (n, false)
        simp only [hni, ↓reduceIte]
      rw [hu_i]
      exact mem_of_mem_nhds hU
    simpa only [evalUniform_apply] using hpt_tend.unique hconst
  rw [tendsto_uniformSpaceFn_iff, tendstoUniformlyBase_iff] at hf_tend
  obtain ⟨i₀, hi₀⟩ := hf_tend 0 (fun n ↦ {(n, false)}) fun n ↦
    ⟨mem_natBoolOverlapBase_cover_zero.mpr (Or.inr ⟨n, rfl⟩), by rw [hpt n]; rfl⟩
  have hbad := hi₀ i₀ (Nat.le_refl i₀.down) (i₀.down + 1)
  change (if i₀.down + 1 ≤ i₀.down then (i₀.down + 1, false) else (i₀.down + 1, true)) ∈
    ({(i₀.down + 1, false)} : Set (ℕ × Bool)) at hbad
  simp at hbad

/-- Repaired Theorem 5.10 for general families `𝔖` covering `Y`:
if `BX` is a complete partition graded base and `⋃₀ 𝔖 = Set.univ`, then
`homUniformOnGradedBase BX 𝔖` is a complete partition graded base (hence complete `sb`-space). -/
theorem isComplete_homUniformOnGradedBase [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) (hcomp : BX.IsComplete) {𝔖 : Set (Set Y)}
    (hcov : ⋃₀ 𝔖 = Set.univ) :
    (homUniformOnGradedBase (Y := Y) BX 𝔖).IsComplete := by
  classical
  intro u hu
  have hpt_conv : ∀ y : Y, ∃ x : X, (u.comp (evalUniformOn BX 𝔖 y)).Tendsto x := fun y ↦
    hcomp _ (isCauchy_evalUniformOn BX hcov hu y)
  choose f hf_tend using hpt_conv
  refine ⟨WithTopology.toTopology _ f, ?_⟩
  rw [tendsto_uniformOnSpace_iff, tendstoUniformlyOnFamily_iff]
  intro Z hZ
  rw [tendstoUniformlyOnBase_iff]
  intro ε O hO
  let L : List (𝔖 × E) := [⟨⟨Z, hZ⟩, ε⟩]
  let P_fun : u.index → Y → Set X := fun j y ↦
    (BX.isCover ε (WithTopology.ofTopology (u.toFun j) y)).choose
  let P : GradedBase.HomogeneousSelection (homUniformOnGradedBase BX 𝔖) L u :=
    { toFun := fun j ↦
        (WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube Z (P_fun j)) ∩ Set.univ
      mem_cover := fun j ↦ by
        rw [mem_homUniformOnGradedBase_cover_iff, listTubeInter_cons, listTubeInter_nil]
        exact ⟨P_fun j, Set.univ,
          fun y _ ↦ (BX.isCover ε (WithTopology.ofTopology (u.toFun j) y)).choose_spec.1,
          rfl, rfl⟩
      mem_toFun := fun j ↦
        ⟨by
          rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
          intro y _
          exact (BX.isCover ε (WithTopology.ofTopology (u.toFun j) y)).choose_spec.2, trivial⟩ }
  obtain ⟨j₀, hj₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hu) L P
  obtain ⟨j₁, hj₁, _⟩ := u.directed.directed j₀ j₀
  obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₁ hj₁)
  refine ⟨i₀, fun i hi y hyZ ↦ ?_⟩
  have hi_mem : WithTopology.ofTopology (u.toFun i) y ∈ P_fun j₁ y := by
    have hmem := (hi₀ i hi).1
    rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
    exact hmem y hyZ
  have hopen_O : IsOpen (O y) := BX.isOpen_mem ε (O y) (hO y hyZ).1
  have hf_y : (u.comp fun g ↦ WithTopology.ofTopology g y).Tendsto (f y) := by
    simpa only [DirectedNet.comp_def, Function.comp_def, evalUniformOn_apply] using hf_tend y
  obtain ⟨iy, hiy⟩ := DirectedNet.tendsto_iff.mp hf_y (O y) (hopen_O.mem_nhds (hO y hyZ).2)
  obtain ⟨i₂, hi₂₀, hi₂y⟩ := u.directed.directed i₀ iy
  have hi₂_P : WithTopology.ofTopology (u.toFun i₂) y ∈ P_fun j₁ y := by
    have hmem := (hi₀ i₂ hi₂₀).1
    rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
    exact hmem y hyZ
  have hPO_eq : P_fun j₁ y = O y :=
    hBX ε (P_fun j₁ y) (O y) (WithTopology.ofTopology (u.toFun i₂) y)
      (BX.isCover ε (WithTopology.ofTopology (u.toFun j₁) y)).choose_spec.1
      (hO y hyZ).1 hi₂_P (hiy i₂ hi₂y)
  rwa [← hPO_eq]

/-- Repaired Theorem 5.10: if `BX` is a complete partition graded base, then
`homUniformGradedBase BX` is a complete partition graded base (`IsPartitionBase` and
`IsComplete`). -/
theorem isComplete_homUniformGradedBase [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) (hcomp : BX.IsComplete) :
    (homUniformGradedBase (Y := Y) BX).IsComplete := by
  classical
  intro u hu
  have hpt_conv : ∀ y : Y, ∃ x : X, (u.comp (evalUniform BX y)).Tendsto x := fun y ↦
    hcomp _ (isCauchy_evalUniform BX hu y)
  choose f hf_tend using hpt_conv
  refine ⟨WithTopology.toTopology _ f, ?_⟩
  rw [tendsto_uniformSpaceFn_iff, tendstoUniformlyBase_iff]
  intro ε O hO
  let P_fun : u.index → Y → Set X := fun j y ↦
    (BX.isCover ε (WithTopology.ofTopology (u.toFun j) y)).choose
  let P : GradedBase.HomogeneousSelection (homUniformGradedBase BX) ε u :=
    { toFun := fun j ↦ WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ (P_fun j)
      mem_cover := fun j ↦ mem_homUniformGradedBase_cover_iff.mpr
        ⟨P_fun j, fun y ↦
          (BX.isCover ε (WithTopology.ofTopology (u.toFun j) y)).choose_spec.1, rfl⟩
      mem_toFun := fun j ↦ by
        rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
        intro y _
        exact (BX.isCover ε (WithTopology.ofTopology (u.toFun j) y)).choose_spec.2 }
  obtain ⟨j₀, hj₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hu) ε P
  obtain ⟨j₁, hj₁, _⟩ := u.directed.directed j₀ j₀
  obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₁ hj₁)
  refine ⟨i₀, fun i hi y ↦ ?_⟩
  have hi_mem : WithTopology.ofTopology (u.toFun i) y ∈ P_fun j₁ y := by
    have hmem : u.toFun i ∈
        WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ (P_fun j₁) := hi₀ i hi
    rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
    exact hmem y trivial
  have hf_y : (u.comp fun g ↦ WithTopology.ofTopology g y).Tendsto (f y) := by
    simpa only [DirectedNet.comp_def, Function.comp_def, evalUniform_apply] using hf_tend y
  obtain ⟨iy, hiy⟩ := DirectedNet.tendsto_iff.mp hf_y (O y)
    ((BX.isOpen_mem ε (O y) (hO y).1).mem_nhds (hO y).2)
  obtain ⟨i₂, hi₂₀, hi₂y⟩ := u.directed.directed i₀ iy
  have hi₂_P : WithTopology.ofTopology (u.toFun i₂) y ∈ P_fun j₁ y := by
    have hmem : u.toFun i₂ ∈
        WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ (P_fun j₁) :=
      hi₀ i₂ hi₂₀
    rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
    exact hmem y trivial
  have hPO_eq : P_fun j₁ y = O y :=
    hBX ε (P_fun j₁ y) (O y) (WithTopology.ofTopology (u.toFun i₂) y)
      (BX.isCover ε (WithTopology.ofTopology (u.toFun j₁) y)).choose_spec.1
      (hO y).1 hi₂_P (hiy i₂ hi₂y)
  rwa [← hPO_eq]

/-- Constant map `y ↦ x` in `Y → X`. -/
def constMap (Y : Type u) {X : Type u} (x : X) : Y → X := fun _ ↦ x

@[simp, grind =]
theorem constMap_apply {Y X : Type u} (x : X) (y : Y) : constMap Y x y = x := by rfl

/-- Constant map `y ↦ x` viewed in `UniformSpaceFn BX`. -/
def constUniform [TopologicalSpace X] (BX : GradedBase X E) (x : X) :
    UniformSpaceFn (Y := Y) BX :=
  WithTopology.toTopology (homUniformTopology BX) (constMap Y x)

@[simp, grind =]
theorem constUniform_apply [TopologicalSpace X] (BX : GradedBase X E) (x : X) (y : Y) :
    WithTopology.ofTopology (constUniform (Y := Y) BX x) y = x := by rfl

/-- The embedding `constMap Y : X → (Y → X)` is continuous into `Pi.topologicalSpace`. -/
theorem continuous_constMap_pi [TopologicalSpace X] :
    Continuous (constMap Y : X → (Y → X)) :=
  continuous_pi fun _ ↦ continuous_id

/-- On a partition graded base `BX`, `constUniform BX : X → UniformSpaceFn BX` is a uniform
map (hence continuous and Cauchy-continuous), because every homogeneous selection at a constant
map is constant across `Y`. -/
theorem isUniformMap_constUniform [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) :
    BX.IsUniformMap (homUniformGradedBase (Y := Y) BX) (constUniform (Y := Y) BX) := by
  intro u v huv ε P
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    let O_sub : GradedBase.HomogeneousSelection BX ε v :=
      { toFun := fun j ↦ (mem_homUniformGradedBase_cover_iff.mp (P.mem_cover j)).choose y₀
        mem_cover := fun j ↦
          (mem_homUniformGradedBase_cover_iff.mp (P.mem_cover j)).choose_spec.1 y₀
        mem_toFun := fun j ↦ by
          have hmem := P.mem_toFun j
          rw [(mem_homUniformGradedBase_cover_iff.mp (P.mem_cover j)).choose_spec.2,
            WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
          simpa only [DirectedNet.comp_toFun, Function.comp_apply, constUniform_apply] using
            hmem y₀ trivial }
    obtain ⟨j₀, hj₀⟩ := huv ε O_sub
    refine ⟨j₀, fun j hj ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
    refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ ?_⟩
    have hP_spec := (mem_homUniformGradedBase_cover_iff.mp (P.mem_cover j)).choose_spec
    rw [hP_spec.2, WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
    intro y _
    have hmem_j := P.mem_toFun j
    rw [hP_spec.2, WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem_j
    have hOeq := hBX ε _ _ (v.toFun j) (hP_spec.1 y₀) (hP_spec.1 y)
      (by
        have h0 := hmem_j y₀ trivial
        change WithTopology.ofTopology (constUniform BX (v.toFun j)) y₀ ∈ _ at h0
        rwa [constUniform_apply] at h0)
      (by
        have hy' := hmem_j y trivial
        change WithTopology.ofTopology (constUniform BX (v.toFun j)) y ∈ _ at hy'
        rwa [constUniform_apply] at hy')
    rw [← hOeq]
    exact hi₀ i hi
  · rw [not_nonempty_iff] at hY
    obtain ⟨j₀⟩ := v.directed.nonempty
    obtain ⟨i₀⟩ := u.directed.nonempty
    refine ⟨j₀, fun j _ ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i _ ↦ ?_⟩⟩
    have hP_spec := (mem_homUniformGradedBase_cover_iff.mp (P.mem_cover j)).choose_spec
    rw [hP_spec.2, WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
    intro y
    exact False.elim (hY.false y)

/-- On a partition graded base `BX`, `constUniform BX : X → UniformSpaceFn BX` is continuous. -/
theorem continuous_constUniform [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) : Continuous (constUniform (Y := Y) BX) :=
  (isUniformMap_constUniform hBX).continuous

/-- For Hausdorff `X`, the subspace of constant maps `Set.range (constMap Y)` is closed in
`(Y → X, Pi.topologicalSpace)`. -/
theorem isClosed_constRange_pi [TopologicalSpace X] [T2Space X] :
    IsClosed (Set.range (constMap Y : X → (Y → X))) := by
  rw [isClosed_iff_forall_tendsto]
  intro u f hu huf
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    choose x hx using fun i : u.index ↦ Set.mem_range.mp (hu i)
    refine ⟨f y₀, funext fun y ↦ ?_⟩
    have hpt : ∀ z : Y, (u.comp (fun g ↦ g z)).Tendsto (f z) := fun z ↦
      huf.comp (continuous_apply z)
    have hcomp_eq : u.comp (fun g ↦ g y) = u.comp (fun g ↦ g y₀) := by
      cases u
      rw [DirectedNet.comp_def, DirectedNet.comp_def]
      congr 1
      funext i
      exact (congrFun (hx i) y).symm.trans (congrFun (hx i) y₀)
    have h_eq : f y = f y₀ := (hpt y).unique (hcomp_eq ▸ hpt y₀)
    simpa only [constMap_apply] using h_eq.symm
  · rw [not_nonempty_iff] at hY
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      exact ⟨x₀, funext fun y ↦ False.elim (hY.false y)⟩
    · rw [not_nonempty_iff] at hX
      obtain ⟨i₀⟩ := u.directed.nonempty
      obtain ⟨x₀, _⟩ := hu i₀
      exact False.elim (hX.false x₀)

/-- For Hausdorff `X`, the subspace of constant maps is closed in `UniformSpaceFn BX`
(matching lines 833–834 of `Completeness.tex`). -/
theorem isClosed_constRange_uniformSpaceFn [TopologicalSpace X] [T2Space X] (BX : GradedBase X E) :
    IsClosed (Set.range (constUniform (Y := Y) BX)) := by
  rw [isClosed_uniformOnSpace_iff, isUniformlyClosedOnFamilyUniv_iff]
  intro u f hu hconv
  have hconv_pi : @DirectedNet.Tendsto (Y → X) Pi.topologicalSpace u f := by
    rw [← homPointwiseTopology_eq_pi (Y := Y) BX,
      homPointwiseTopology_def, tendsto_homUniformOnTopology_iff]
    rw [← tendstoUniformlyBase_iff_singleton_univ] at hconv
    rw [tendstoUniformlyOnFamily_iff]
    rintro _ hS
    rw [tendstoUniformlyOnBase_iff]
    intro ε O hO
    obtain ⟨y, rfl⟩ := mem_singletonFamily_iff.mp hS
    classical
    let O' : Y → Set X := fun z ↦ if z = y then O y else (BX.isCover ε (f z)).choose
    have hO' : ∀ z : Y, O' z ∈ BX.cover ε ∧ f z ∈ O' z := fun z ↦ by
      by_cases hzy : z = y <;> simp only [O', hzy, ↓reduceIte]
      exacts [hO y rfl, (BX.isCover ε (f z)).choose_spec]
    obtain ⟨i₀, hi₀⟩ := tendstoUniformlyBase_iff.mp hconv ε O' hO'
    exact ⟨i₀, fun i hi z hz ↦ by subst hz; simpa only [O', ↓reduceIte] using hi₀ i hi z⟩
  have hu_pi : ∀ i : u.index, u.toFun i ∈ Set.range (constMap Y : X → (Y → X)) := fun i ↦ by
    obtain ⟨x, hx⟩ := hu i
    exact ⟨x, funext fun y ↦ by
      have hxy := congrFun (congrArg WithTopology.ofTopology hx) y
      simpa only [constUniform_apply, constMap_apply] using hxy⟩
  obtain ⟨x, hx⟩ := (@isClosed_constRange_pi Y X _ _).closure_eq ▸
    (@mem_closure_iff_exists_isNetTendsto (Y → X) Pi.topologicalSpace).mpr
      ⟨u.index, u.rel, u.toFun, u.directed, hu_pi, hconv_pi⟩
  refine ⟨x, ?_⟩
  apply WithTopology.ofTopology_injective _
  simpa only [Set.mem_preimage] using hx ▸ rfl

/-- Whenever `Y` is nonempty, `BX.IsPartitionBase`, and `homUniformGradedBase BX` is complete,
`BX` is complete (no Hausdorff assumption needed for the partition-base converse!). -/
theorem isComplete_of_homUniformGradedBase [TopologicalSpace X] [Nonempty Y] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) (hcomp : (homUniformGradedBase (Y := Y) BX).IsComplete) :
    BX.IsComplete := by
  intro u hu
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let v : DirectedNet (UniformSpaceFn (Y := Y) BX) := u.comp (constUniform BX)
  have hv_cauchy : (homUniformGradedBase (Y := Y) BX).IsCauchy v :=
    (isUniformMap_constUniform hBX).isCauchyContinuousMap hu
  obtain ⟨f, hf_tend⟩ := hcomp v hv_cauchy
  have hcomp_eval : (v.comp (evalUniform BX y₀)) = u := by
    cases u with
    | mk idx rel dir g =>
      dsimp only [v]
      rw [DirectedNet.comp_def, DirectedNet.comp_def]
      congr 1
      funext i
      simp only [Function.comp_apply, evalUniform_apply, constUniform_apply]
  exact ⟨evalUniform BX y₀ f, hcomp_eval ▸ tendsto_evalUniform BX hf_tend y₀⟩

/-- Repaired converse of Theorem 5.10: when `Y` is nonempty and `BX` is a
partition graded base, `BX` is complete iff `homUniformGradedBase BX` is complete. -/
theorem isComplete_iff_homUniformGradedBase [TopologicalSpace X] [Nonempty Y]
    {BX : GradedBase X E} (hBX : BX.IsPartitionBase) :
    BX.IsComplete ↔ (homUniformGradedBase (Y := Y) BX).IsComplete :=
  ⟨fun hcomp ↦ isComplete_homUniformGradedBase hBX hcomp,
    fun hcomp ↦ isComplete_of_homUniformGradedBase hBX hcomp⟩

/-- Joint non-vacuity witness for `isComplete_iff_homUniformGradedBase` and
`isComplete_homUniformGradedBase` on the infinite Cantor target `ℕ → Bool`. -/
theorem isComplete_homUniformGradedBase_cantor :
    (homUniformGradedBase (Y := ℕ) cantorGradedBase).IsComplete :=
  (isComplete_iff_homUniformGradedBase (Y := ℕ) isPartitionBase_cantorGradedBase).mp
    isComplete_cantorGradedBase

end FunctionSpaceCompleteness

end BaseSpace

end Papers.arxiv_2603_04627
