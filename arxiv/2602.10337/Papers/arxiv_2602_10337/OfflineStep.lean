module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10337.Rebalancing

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith

/-!
# Offline Algorithm Single-Step Chasing and Potential Analysis

Formalization of Sections 3.2–3.4 (`def:cut-invariants`, `def:potential`, unnumbered edit-distance
lemma, `sec:single_recoloring`, `lem:case1`, `lem:case2`, `lem:case3`, `cor:step`,
`main.tex:300-306, 355-822`) of *Online Bisection with Ring Demands* (`arXiv:2602.10337`).

## Main definitions

* `Papers.arxiv_2602_10337.MaintainsCutInvariants`: Definition `def:cut-invariants`
  ($\mathrm{cut}(\mathrm{OFF}) \subseteq \mathrm{cut}(\mathrm{OPT})$ and
  $|\mathrm{cut}(\mathrm{OFF})| = \min\{2k, |\mathrm{cut}(\mathrm{OPT})|\}$).
* `Papers.arxiv_2602_10337.greenSectors₀`, `greenSectors₁`, `greenSectors`, `potential`:
  Definition `def:potential` ($\Phi_0, \Phi_1, \Phi, \phi = |\Phi|$).
* `Papers.arxiv_2602_10337.offSingleStep`: deterministic response of `OFF` to a single-node
  recoloring of `OPT` (`sec:single_recoloring`, `main.tex:455-475`).
* `Papers.arxiv_2602_10337.contGreenSectors`: continuation potential set $\Phi^t_*$.

## Main results

* `Papers.arxiv_2602_10337.lem_potential_min_recolor`: Unnumbered Lemma (`main.tex:426-428`):
  $\Phi$ is the minimum-cardinality set of nodes that `OFF` must recolor to match `OPT` or its
  complement.
* `Papers.arxiv_2602_10337.offSingleStep_maintainsCutInvariants`: `offSingleStep` preserves
  `MaintainsCutInvariants`.
* `Papers.arxiv_2602_10337.lem_case1`: Lemma `lem:case1` (`main.tex:491-494`).
* `Papers.arxiv_2602_10337.lem_case2`: Lemma `lem:case2` (`main.tex:585-588`).
* `Papers.arxiv_2602_10337.lem_case3`: Lemma `lem:case3` (`main.tex:679-682`).
* `Papers.arxiv_2602_10337.cor_step`: Corollary `cor:step` (`main.tex:819-822`):
  $\mathrm{OFF}^t_{\mathrm{REC}} + \Delta^t \phi \le 1 = \mathrm{OPT}^t_{\mathrm{REC}}$.
-/

public section

namespace Papers.arxiv_2602_10337

section PotentialAndStep

variable {n : ℕ} [NeZero n]

/-- **Definition `def:cut-invariants`** (`main.tex:300-306`): offline coloring `off` maintains
cut-edge invariants with respect to `opt` and parameter `k` if
$\mathrm{cut}(\mathrm{off}) \subseteq \mathrm{cut}(\mathrm{opt})$ and
$|\mathrm{cut}(\mathrm{off})| = \min\{2k, |\mathrm{cut}(\mathrm{opt})|\}$. -/
def MaintainsCutInvariants (k : ℕ) (opt off : Coloring n) : Prop :=
  cutEdges off ⊆ cutEdges opt ∧ (cutEdges off).card = min (2 * k) (cutEdges opt).card

theorem maintainsCutInvariants_iff (k : ℕ) (opt off : Coloring n) :
    MaintainsCutInvariants k opt off ↔
      cutEdges off ⊆ cutEdges opt ∧ (cutEdges off).card = min (2 * k) (cutEdges opt).card := by rfl

/-- Set of vertices where colorings `c₁` and `c₂` disagree. -/
def diffSet (c₁ c₂ : Coloring n) : Finset (ZMod n) :=
  Finset.univ.filter fun v ↦ c₁ v ≠ c₂ v

/-- Set of vertices where colorings `c₁` and `c₂` agree. -/
def sameSet (c₁ c₂ : Coloring n) : Finset (ZMod n) :=
  Finset.univ.filter fun v ↦ c₁ v = c₂ v

/-- Pointwise XOR of two colorings (`true` where they disagree, `false` where they agree). -/
def xorColoring (c₁ c₂ : Coloring n) : Coloring n :=
  fun v ↦ xor (c₁ v) (c₂ v)

theorem mem_diffSet_iff (c₁ c₂ : Coloring n) (v : ZMod n) :
    v ∈ diffSet c₁ c₂ ↔ c₁ v ≠ c₂ v := by
  simp [diffSet]

theorem mem_sameSet_iff (c₁ c₂ : Coloring n) (v : ZMod n) :
    v ∈ sameSet c₁ c₂ ↔ c₁ v = c₂ v := by
  simp [sameSet]

theorem card_diffSet_eq_recolorCost (c₁ c₂ : Coloring n) :
    (diffSet c₁ c₂).card = recolorCost c₁ c₂ := by
  rw [recolorCost_eq_card]; rfl

theorem sameSet_eq_compl_diffSet (c₁ c₂ : Coloring n) :
    sameSet c₁ c₂ = (diffSet c₁ c₂)ᶜ := by
  ext v; simp [sameSet, diffSet]

theorem card_diffSet_add_card_sameSet (c₁ c₂ : Coloring n) :
    (diffSet c₁ c₂).card + (sameSet c₁ c₂).card = n := by
  rw [sameSet_eq_compl_diffSet, Finset.card_add_card_compl, ZMod.card]

theorem diffSet_flipSet_self (c : Coloring n) (S : Finset (ZMod n)) :
    diffSet c (flipSet c S) = S := by
  ext v
  simp only [mem_diffSet_iff, flipSet_apply]
  by_cases hv : v ∈ S <;> cases c v <;> simp [hv]

theorem flipSet_diffSet (c₁ c₂ : Coloring n) :
    flipSet c₂ (diffSet c₁ c₂) = c₁ := by
  funext v
  simp only [flipSet_apply, mem_diffSet_iff]
  cases hc1 : c₁ v <;> cases hc2 : c₂ v <;> simp

theorem flipSet_sameSet (c₁ c₂ : Coloring n) :
    flipSet c₂ (sameSet c₁ c₂) = flipColoring c₁ := by
  funext v
  simp only [flipSet_apply, mem_sameSet_iff, flipColoring_apply]
  cases hc1 : c₁ v <;> cases hc2 : c₂ v <;> simp

theorem diffSet_flipSet_flipSet (c₁ c₂ : Coloring n) (S₁ S₂ : Finset (ZMod n)) :
    diffSet (flipSet c₁ S₁) (flipSet c₂ S₂) = symmDiff (diffSet c₁ c₂) (symmDiff S₁ S₂) := by
  ext v
  simp only [mem_diffSet_iff, flipSet_apply, Finset.mem_symmDiff]
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;>
    cases hc1 : c₁ v <;> cases hc2 : c₂ v <;> simp [h1, h2]

theorem sameSet_flipSet_flipSet (c₁ c₂ : Coloring n) (S₁ S₂ : Finset (ZMod n)) :
    sameSet (flipSet c₁ S₁) (flipSet c₂ S₂) = symmDiff (sameSet c₁ c₂) (symmDiff S₁ S₂) := by
  ext v
  simp only [mem_sameSet_iff, flipSet_apply, Finset.mem_symmDiff]
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;>
    cases hc1 : c₁ v <;> cases hc2 : c₂ v <;> simp [h1, h2]

theorem cutEdges_xorColoring (c₁ c₂ : Coloring n) :
    cutEdges (xorColoring c₁ c₂) = symmDiff (cutEdges c₁) (cutEdges c₂) := by
  ext e
  simp only [mem_cutEdges_iff, xorColoring, Finset.mem_symmDiff]
  cases c₁ e <;> cases c₁ (e + 1) <;> cases c₂ e <;> cases c₂ (e + 1) <;> decide

theorem cutEdges_xorColoring_of_subset {opt off : Coloring n}
    (hsub : cutEdges off ⊆ cutEdges opt) :
    cutEdges (xorColoring opt off) = cutEdges opt \ cutEdges off := by
  rw [cutEdges_xorColoring]
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · exact absurd (hsub h1) h2
  · exact Or.inl

theorem isValidCutSet_sdiff {opt off : Coloring n} (hsub : cutEdges off ⊆ cutEdges opt) :
    IsValidCutSet (cutEdges opt \ cutEdges off) := by
  rw [← cutEdges_xorColoring_of_subset hsub]
  exact cutEdges_even (xorColoring opt off)

/-! ### Definition `def:potential`: Green sectors $\Phi_0, \Phi_1, \Phi$ -/

/-- First alternating union $\Phi_0$ of clockwise arcs between cut-edges of
$\mathrm{cut}(\mathrm{opt}) \setminus \mathrm{cut}(\mathrm{off})$ (`def:potential`). -/
def greenSectors₀ (opt off : Coloring n) : Finset (ZMod n) :=
  let M := cutEdges opt \ cutEdges off
  if hpos : 0 < M.card then
    ((Finset.range M.card).filter Even).biUnion (cutArc M hpos)
  else ∅

/-- Second alternating union $\Phi_1$ of clockwise arcs between cut-edges of
$\mathrm{cut}(\mathrm{opt}) \setminus \mathrm{cut}(\mathrm{off})$ (`def:potential`). -/
def greenSectors₁ (opt off : Coloring n) : Finset (ZMod n) :=
  let M := cutEdges opt \ cutEdges off
  if hpos : 0 < M.card then
    ((Finset.range M.card).filter fun i ↦ ¬Even i).biUnion (cutArc M hpos)
  else Finset.univ

/-- **Definition `def:potential`** (`main.tex:361-370`): the green-sector set $\Phi$, defined as
the smaller of $\Phi_0$ and $\Phi_1$ (breaking ties in favor of $\Phi_0$). -/
def greenSectors (opt off : Coloring n) : Finset (ZMod n) :=
  if (greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card then
    greenSectors₀ opt off
  else greenSectors₁ opt off

/-- Potential function $\phi = |\Phi|$ (`main.tex:487`). -/
def potential (opt off : Coloring n) : ℕ :=
  (greenSectors opt off).card

private lemma greenSectors₀_of_pos {opt off : Coloring n}
    (hpos : 0 < (cutEdges opt \ cutEdges off).card) :
    greenSectors₀ opt off =
      ((Finset.range (cutEdges opt \ cutEdges off).card).filter Even).biUnion
        (cutArc (cutEdges opt \ cutEdges off) hpos) := by
  unfold greenSectors₀
  dsimp only
  simp only [hpos, ↓reduceDIte]

private lemma greenSectors₁_of_pos {opt off : Coloring n}
    (hpos : 0 < (cutEdges opt \ cutEdges off).card) :
    greenSectors₁ opt off =
      ((Finset.range (cutEdges opt \ cutEdges off).card).filter fun i ↦ ¬Even i).biUnion
        (cutArc (cutEdges opt \ cutEdges off) hpos) := by
  unfold greenSectors₁
  dsimp only
  simp only [hpos, ↓reduceDIte]

private lemma greenSectors₀_of_not_pos {opt off : Coloring n}
    (hpos : ¬0 < (cutEdges opt \ cutEdges off).card) :
    greenSectors₀ opt off = ∅ := by
  unfold greenSectors₀
  dsimp only
  simp only [hpos, ↓reduceDIte]

private lemma greenSectors₁_of_not_pos {opt off : Coloring n}
    (hpos : ¬0 < (cutEdges opt \ cutEdges off).card) :
    greenSectors₁ opt off = Finset.univ := by
  unfold greenSectors₁
  dsimp only
  simp only [hpos, ↓reduceDIte]

theorem greenSectors_eq_diff_or_same {opt off : Coloring n}
    (hsub : cutEdges off ⊆ cutEdges opt) :
    (greenSectors₀ opt off = diffSet opt off ∧ greenSectors₁ opt off = sameSet opt off) ∨
      (greenSectors₀ opt off = sameSet opt off ∧ greenSectors₁ opt off = diffSet opt off) := by
  set M := cutEdges opt \ cutEdges off
  set x := xorColoring opt off
  have hcut_x : cutEdges x = M := cutEdges_xorColoring_of_subset hsub
  have hdiff_x : diffSet opt off = Finset.univ.filter (fun v : ZMod n ↦ x v = true) := by
    ext v; simp only [mem_diffSet_iff, Finset.mem_filter, Finset.mem_univ, true_and, x, xorColoring]
    cases opt v <;> cases off v <;> decide
  have hsame_x : sameSet opt off = Finset.univ.filter (fun v : ZMod n ↦ x v = false) := by
    ext v; simp only [mem_sameSet_iff, Finset.mem_filter, Finset.mem_univ, true_and, x, xorColoring]
    cases opt v <;> cases off v <;> decide
  by_cases hpos : 0 < M.card
  · have hMval : IsValidCutSet M := isValidCutSet_sdiff hsub
    rcases (isValidCutSet_iff M).mp hMval with ⟨m, hm⟩
    have h2 : 2 ≤ M.card := by omega
    have h2x : 2 ≤ (cutEdges x).card := hcut_x.symm ▸ h2
    have hmem_even : ∀ v : ZMod n,
        v ∈ greenSectors₀ opt off ↔ x v = x (nthCutEdge M hpos 1) := by
      intro v
      rw [greenSectors₀_of_pos hpos]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hev⟩, hv⟩
        have hmono := cutArc_monochromatic x h2x (by simpa [hcut_x] using hi)
          (by simpa [hcut_x] using hv)
        have hcol := cutArc_color_eq x h2x i
        have h1 : x v = x (nthCutEdge M hpos (i + 1)) := by simpa [hcut_x] using hmono
        have h2' : x (nthCutEdge M hpos (i + 1)) =
            if Even i then x (nthCutEdge M hpos 1) else !x (nthCutEdge M hpos 1) := by
          simpa [hcut_x] using hcol
        rw [h1, h2']
        simp only [hev, ↓reduceIte]
      · intro hxv
        have hv_all : v ∈ (Finset.range M.card).biUnion (cutArc M hpos) := by
          rw [cutArc_biUnion_eq_univ M h2]; exact Finset.mem_univ v
        rcases Finset.mem_biUnion.mp hv_all with ⟨i, hi, hv⟩
        rw [Finset.mem_range] at hi
        have hmono := cutArc_monochromatic x h2x (hcut_x.symm ▸ hi) (by simpa [hcut_x] using hv)
        have hcol := cutArc_color_eq x h2x i
        have h1 : x v = x (nthCutEdge M hpos (i + 1)) := by simpa [hcut_x] using hmono
        have h2' : x (nthCutEdge M hpos (i + 1)) =
            if Even i then x (nthCutEdge M hpos 1) else !x (nthCutEdge M hpos 1) := by
          simpa [hcut_x] using hcol
        refine ⟨i, ⟨hi, ?_⟩, hv⟩
        by_contra hodd
        rw [h1, h2'] at hxv
        simp only [hodd, ↓reduceIte] at hxv
        cases hx1 : x (nthCutEdge M hpos 1) <;> simp [hx1] at hxv
    have hmem_odd : ∀ v : ZMod n,
        v ∈ greenSectors₁ opt off ↔ x v = !x (nthCutEdge M hpos 1) := by
      intro v
      rw [greenSectors₁_of_pos hpos]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hodd⟩, hv⟩
        have hmono := cutArc_monochromatic x h2x (by simpa [hcut_x] using hi)
          (by simpa [hcut_x] using hv)
        have hcol := cutArc_color_eq x h2x i
        have h1 : x v = x (nthCutEdge M hpos (i + 1)) := by simpa [hcut_x] using hmono
        have h2' : x (nthCutEdge M hpos (i + 1)) =
            if Even i then x (nthCutEdge M hpos 1) else !x (nthCutEdge M hpos 1) := by
          simpa [hcut_x] using hcol
        rw [h1, h2']
        simp only [hodd, ↓reduceIte]
      · intro hxv
        have hv_all : v ∈ (Finset.range M.card).biUnion (cutArc M hpos) := by
          rw [cutArc_biUnion_eq_univ M h2]; exact Finset.mem_univ v
        rcases Finset.mem_biUnion.mp hv_all with ⟨i, hi, hv⟩
        rw [Finset.mem_range] at hi
        have hmono := cutArc_monochromatic x h2x (hcut_x.symm ▸ hi) (by simpa [hcut_x] using hv)
        have hcol := cutArc_color_eq x h2x i
        have h1 : x v = x (nthCutEdge M hpos (i + 1)) := by simpa [hcut_x] using hmono
        have h2' : x (nthCutEdge M hpos (i + 1)) =
            if Even i then x (nthCutEdge M hpos 1) else !x (nthCutEdge M hpos 1) := by
          simpa [hcut_x] using hcol
        refine ⟨i, ⟨hi, ?_⟩, hv⟩
        intro hev
        rw [h1, h2'] at hxv
        simp only [hev, ↓reduceIte] at hxv
        cases hx1 : x (nthCutEdge M hpos 1) <;> simp [hx1] at hxv
    cases hx1 : x (nthCutEdge M hpos 1)
    · right
      constructor
      · ext v; rw [hmem_even v, hx1, hsame_x]; simp
      · ext v; rw [hmem_odd v, hx1, hdiff_x]; simp
    · left
      constructor
      · ext v; rw [hmem_even v, hx1, hdiff_x]; simp
      · ext v; rw [hmem_odd v, hx1, hsame_x]; simp
  · have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcut_eq : cutEdges opt = cutEdges off := by
      ext e
      constructor
      · intro he
        by_contra hnot
        have : e ∈ M := Finset.mem_sdiff.mpr ⟨he, hnot⟩
        rw [hM0] at this; exact Finset.notMem_empty e this
      · exact fun he ↦ hsub he
    have h0 : greenSectors₀ opt off = ∅ := greenSectors₀_of_not_pos hpos
    have h1 : greenSectors₁ opt off = Finset.univ := greenSectors₁_of_not_pos hpos
    rcases (cutEdges_eq_iff opt off).mp hcut_eq with heq | hflip
    · left
      rw [h0, h1, heq]
      exact ⟨by ext v; simp [diffSet], by ext v; simp [sameSet]⟩
    · right
      rw [h0, h1, hflip]
      constructor
      · ext v; simp [sameSet, flipColoring_apply]
      · ext v; simp [diffSet, flipColoring_apply]

theorem greenSectors_eq_diff_or_same_self {opt off : Coloring n}
    (hsub : cutEdges off ⊆ cutEdges opt) :
    greenSectors opt off = diffSet opt off ∨ greenSectors opt off = sameSet opt off := by
  unfold greenSectors
  rcases greenSectors_eq_diff_or_same hsub with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · split_ifs
    · exact Or.inl h0
    · exact Or.inr h1
  · split_ifs
    · exact Or.inr h0
    · exact Or.inl h1

theorem potential_eq_min {opt off : Coloring n} (hsub : cutEdges off ⊆ cutEdges opt) :
    potential opt off = min (diffSet opt off).card (sameSet opt off).card := by
  unfold potential greenSectors
  rcases greenSectors_eq_diff_or_same hsub with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    split_ifs with hle
    · exact (min_eq_left hle).symm
    · exact (min_eq_right (le_of_not_ge hle)).symm
  · rw [h0, h1, min_comm]
    split_ifs with hle
    · exact (min_eq_left hle).symm
    · exact (min_eq_right (le_of_not_ge hle)).symm

/-- **Unnumbered Lemma (`main.tex:426-428`)**: $\Phi$ (`greenSectors opt off`) is the
minimum-cardinality set of nodes that `OFF` has to recolor to make its coloring either identical
to or completely opposite to the coloring of `OPT`. -/
theorem lem_potential_min_recolor {opt off : Coloring n} (hsub : cutEdges off ⊆ cutEdges opt) :
    (flipSet off (greenSectors opt off) = opt ∨
      flipSet off (greenSectors opt off) = flipColoring opt) ∧
    ∀ S : Finset (ZMod n),
      (flipSet off S = opt ∨ flipSet off S = flipColoring opt) →
        (greenSectors opt off).card ≤ S.card := by
  constructor
  · rcases greenSectors_eq_diff_or_same_self hsub with h | h
    · left; rw [h, flipSet_diffSet]
    · right; rw [h, flipSet_sameSet]
  · intro S hS
    have hpot : (greenSectors opt off).card =
        min (diffSet opt off).card (sameSet opt off).card := potential_eq_min hsub
    rw [hpot]
    rcases hS with hS | hS
    · have hSeq : S = diffSet opt off := by
        ext v
        have hv := congrFun hS v
        simp only [flipSet_apply, mem_diffSet_iff] at hv ⊢
        by_cases hmem : v ∈ S <;> cases h1 : off v <;> cases h2 : opt v <;> simp_all
      rw [hSeq]
      exact min_le_left _ _
    · have hSeq : S = sameSet opt off := by
        ext v
        have hv := congrFun hS v
        simp only [flipSet_apply, flipColoring_apply, mem_sameSet_iff] at hv ⊢
        by_cases hmem : v ∈ S <;> cases h1 : off v <;> cases h2 : opt v <;> simp_all
      rw [hSeq]
      exact min_le_right _ _

theorem two_mul_potential_le {opt off : Coloring n} (hsub : cutEdges off ⊆ cutEdges opt) :
    2 * potential opt off ≤ n := by
  rw [potential_eq_min hsub]
  have hsum := card_diffSet_add_card_sameSet opt off
  omega

/-! ### Green-sector arc selection for Subcases 3 and 4 -/

/-- Index `0` (if $\Phi = \Phi_0$) or `1` (if $\Phi = \Phi_1$), identifying an arc inside
$\Phi$ when $\mathrm{cut}(\mathrm{opt}) \setminus \mathrm{cut}(\mathrm{off})$ is nonempty. -/
def firstGreenArcIndex (opt off : Coloring n) : ℕ :=
  if (greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card then 0 else 1

theorem firstGreenArc_spec {opt off : Coloring n} (hsub : cutEdges off ⊆ cutEdges opt)
    (hne : (cutEdges opt \ cutEdges off).Nonempty) :
    let M := cutEdges opt \ cutEdges off
    have hpos : 0 < M.card := Finset.card_pos.mpr hne
    let i := firstGreenArcIndex opt off
    let c_x := nthCutEdge M hpos i
    let c_y := nthCutEdge M hpos (i + 1)
    c_x ∈ M ∧ c_y ∈ M ∧ c_x ≠ c_y ∧
      cutArc M hpos i ⊆ greenSectors opt off := by
  intro M hpos i c_x c_y
  have hMval : IsValidCutSet M := isValidCutSet_sdiff hsub
  rcases (isValidCutSet_iff M).mp hMval with ⟨m, hm⟩
  have h2 : 2 ≤ M.card := by omega
  refine ⟨nthCutEdge_mem M hpos i, nthCutEdge_mem M hpos (i + 1),
    nthCutEdge_ne_succ M h2 i, ?_⟩
  unfold greenSectors
  dsimp only [i, firstGreenArcIndex]
  split_ifs with hle
  · rw [greenSectors₀_of_pos hpos]
    intro v hv
    exact Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, ⟨0, rfl⟩⟩, hv⟩
  · rw [greenSectors₁_of_pos hpos]
    intro v hv
    exact Finset.mem_biUnion.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, by decide⟩, hv⟩

/-- Find the index `j < M.card` of `e ∈ M` in `sortedCutEdges M` (returns `0` if `e ∉ M`). -/
def indexOfCutEdge (M : Finset (ZMod n)) (e : ZMod n) : ℕ :=
  (sortedCutEdges M).idxOf e

theorem nthCutEdge_indexOf {M : Finset (ZMod n)} {e : ZMod n} (he : e ∈ M) :
    indexOfCutEdge M e < M.card ∧
      nthCutEdge M (Finset.card_pos.mpr ⟨e, he⟩) (indexOfCutEdge M e) = e := by
  have hmem : e ∈ sortedCutEdges M := (mem_sortedCutEdges_iff M e).mpr he
  have hlt : (sortedCutEdges M).idxOf e < (sortedCutEdges M).length :=
    List.idxOf_lt_length_iff.mpr hmem
  rw [length_sortedCutEdges] at hlt
  refine ⟨hlt, ?_⟩
  rw [nthCutEdge_eq_getElem]
  unfold indexOfCutEdge
  simp only [Nat.mod_eq_of_lt hlt]
  exact List.getElem_idxOf (by rw [length_sortedCutEdges]; exact hlt)

/-- For an edge `e ∈ M = cutEdges opt \ cutEdges off`, select the unique green-sector arc
$A^\circ \subseteq \Phi$ having `e` as one of its endpoints (`main.tex:471`). -/
def greenArcIncidentTo (opt off : Coloring n) (e : ZMod n) : Finset (ZMod n) :=
  let M := cutEdges opt \ cutEdges off
  if hpos : 0 < M.card then
    let j := indexOfCutEdge M e
    let useEven := (greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card
    if (useEven ∧ Even j) ∨ (¬useEven ∧ ¬Even j) then
      cutArc M hpos j
    else
      cutArc M hpos ((j + M.card - 1) % M.card)
  else ∅

theorem greenArcIncidentTo_spec {opt off : Coloring n} (hsub : cutEdges off ⊆ cutEdges opt)
    {e : ZMod n} (he : e ∈ cutEdges opt \ cutEdges off) :
    ∃ c_y ∈ cutEdges opt \ cutEdges off,
      c_y ≠ e ∧
      greenArcIncidentTo opt off e ⊆ greenSectors opt off ∧
      cutEdges (flipSet off (greenArcIncidentTo opt off e)) =
        symmDiff (cutEdges off) {e, c_y} := by
  set M := cutEdges opt \ cutEdges off
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨e, he⟩
  have hMval : IsValidCutSet M := isValidCutSet_sdiff hsub
  rcases (isValidCutSet_iff M).mp hMval with ⟨m, hm⟩
  have h2 : 2 ≤ M.card := by omega
  obtain ⟨hj_lt, hj_eq⟩ := nthCutEdge_indexOf he
  set j := indexOfCutEdge M e
  set useEven := (greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card
  by_cases hdir : (useEven ∧ Even j) ∨ (¬useEven ∧ ¬Even j)
  · -- Arc starts at e = nthCutEdge M hpos j and ends at c_y = nthCutEdge M hpos (j + 1)
    set c_y := nthCutEdge M hpos (j + 1)
    have hcy_mem : c_y ∈ M := nthCutEdge_mem M hpos (j + 1)
    have hne : e ≠ c_y := hj_eq ▸ nthCutEdge_ne_succ M h2 j
    have harc_cut : greenArcIncidentTo opt off e = cutArc M hpos j := by
      unfold greenArcIncidentTo
      dsimp only
      have hpos' : 0 < (cutEdges opt \ cutEdges off).card := hpos
      have hdir' :
          (((greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card ∧
              Even (indexOfCutEdge (cutEdges opt \ cutEdges off) e)) ∨
            (¬(greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card ∧
              ¬Even (indexOfCutEdge (cutEdges opt \ cutEdges off) e))) := hdir
      simp only [hpos', ↓reduceDIte, hdir', ↓reduceIte]; rfl
    have harc_eq : greenArcIncidentTo opt off e = cwArc e c_y := by
      rw [harc_cut, cutArc_eq_cwArc, hj_eq]
    refine ⟨c_y, hcy_mem, hne.symm, ?_, ?_⟩
    · rw [harc_cut]
      unfold greenSectors
      rcases hdir with ⟨hle, hev⟩ | ⟨hnle, hodd⟩
      · dsimp only [useEven] at hle
        simp only [hle, ↓reduceIte]
        rw [greenSectors₀_of_pos hpos]
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hev⟩,
          hv⟩
      · dsimp only [useEven] at hnle
        simp only [hnle, ↓reduceIte]
        rw [greenSectors₁_of_pos hpos]
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hodd⟩,
          hv⟩
    · rw [harc_eq]
      exact cutEdges_flipSet_cwArc off hne
  · -- Arc starts at c_y = nthCutEdge M hpos ((j + M.card - 1) % M.card) and ends at e
    set j' := (j + M.card - 1) % M.card
    have hj'_lt : j' < M.card := Nat.mod_lt _ hpos
    have hj'_succ : nthCutEdge M hpos (j' + 1) = e := by
      rw [← hj_eq]
      apply nthCutEdge_congr_mod
      have hmod1 : (j' + 1) % M.card = (j + M.card) % M.card := by
        dsimp only [j']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j + M.card - 1 + 1 = j + M.card := by omega
        rw [this]
      rw [hmod1, Nat.add_mod_right]
    set c_y := nthCutEdge M hpos j'
    have hcy_mem : c_y ∈ M := nthCutEdge_mem M hpos j'
    have hne : c_y ≠ e := hj'_succ ▸ nthCutEdge_ne_succ M h2 j'
    have harc_cut : greenArcIncidentTo opt off e = cutArc M hpos j' := by
      unfold greenArcIncidentTo
      dsimp only
      have hpos' : 0 < (cutEdges opt \ cutEdges off).card := hpos
      have hdir' :
          ¬(((greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card ∧
              Even (indexOfCutEdge (cutEdges opt \ cutEdges off) e)) ∨
            (¬(greenSectors₀ opt off).card ≤ (greenSectors₁ opt off).card ∧
              ¬Even (indexOfCutEdge (cutEdges opt \ cutEdges off) e))) := hdir
      simp only [hpos', ↓reduceDIte, hdir', ↓reduceIte]; rfl
    have harc_eq : greenArcIncidentTo opt off e = cwArc c_y e := by
      rw [harc_cut, cutArc_eq_cwArc, hj'_succ]
    have hj'_parity : Even j' ↔ ¬Even j := by
      have hj'_val : j' = if j = 0 then M.card - 1 else j - 1 := by
        dsimp only [j']
        split_ifs with hz
        · rw [hz]; simp [Nat.mod_eq_of_lt (by omega : M.card - 1 < M.card)]
        · have : j + M.card - 1 = (j - 1) + M.card := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hj'_val]
      split_ifs with hz
      · rw [hz]
        have : Odd (M.card - 1) := ⟨m - 1, by omega⟩
        simp [Nat.not_even_iff_odd.mpr this]
      · constructor
        · intro ⟨t, ht⟩ ⟨s, hs⟩; omega
        · intro hodd
          rcases Nat.not_even_iff_odd.mp hodd with ⟨s, hs⟩
          exact ⟨s, by omega⟩
    refine ⟨c_y, hcy_mem, hne, ?_, ?_⟩
    · rw [harc_cut]
      unfold greenSectors
      by_cases hle : useEven
      · have hnot_ev : ¬Even j := fun hev ↦ hdir (Or.inl ⟨hle, hev⟩)
        have hev' : Even j' := hj'_parity.mpr hnot_ev
        dsimp only [useEven] at hle
        simp only [hle, ↓reduceIte]
        rw [greenSectors₀_of_pos hpos]
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'_lt, hev'⟩,
          hv⟩
      · have hev : Even j := by
          by_contra hnot; exact hdir (Or.inr ⟨hle, hnot⟩)
        have hodd' : ¬Even j' := fun h ↦ hj'_parity.mp h hev
        dsimp only [useEven] at hle
        simp only [hle, ↓reduceIte]
        rw [greenSectors₁_of_pos hpos]
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨j',
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'_lt, hodd'⟩, hv⟩
    · rw [harc_eq, cutEdges_flipSet_cwArc off hne, Finset.pair_comm]

/-! ### Single-step definition of `OFF` (`sec:single_recoloring`, `main.tex:455-475`) -/

/-- `OPT` shifts an existing cut-edge when flipping `w` (exactly one of `w - 1, w` was a
cut-edge of `opt`). -/
def OptShiftsCutEdge (opt : Coloring n) (w : ZMod n) : Prop :=
  (w - 1 ∈ cutEdges opt) ≠ (w ∈ cutEdges opt)

/-- `OPT` introduces two new adjacent cut-edges when flipping `w` (neither `w - 1` nor `w` was a
cut-edge of `opt`). -/
def OptAddsTwoCutEdges (opt : Coloring n) (w : ZMod n) : Prop :=
  w - 1 ∉ cutEdges opt ∧ w ∉ cutEdges opt

/-- `OPT` removes two adjacent cut-edges when flipping `w` (both `w - 1` and `w` were cut-edges
of `opt`). -/
def OptRemovesTwoCutEdges (opt : Coloring n) (w : ZMod n) : Prop :=
  w - 1 ∈ cutEdges opt ∧ w ∈ cutEdges opt

/-- Deterministic single-step update of `OFF` responding to `OPT` flipping node `w`
(`sec:single_recoloring`, `main.tex:455-475`). -/
def offSingleStep (k : ℕ) (opt off : Coloring n) (w : ZMod n) : Coloring n :=
  let e₁ := w - 1
  let e₂ := w
  if e₁ ∈ cutEdges opt ∧ e₂ ∈ cutEdges opt then
    -- Case 3: OPT removes two adjacent cut-edges e₁, e₂
    if e₁ ∉ cutEdges off ∧ e₂ ∉ cutEdges off then
      off
    else if e₁ ∈ cutEdges off ∧ e₂ ∈ cutEdges off then
      let M := cutEdges opt \ cutEdges off
      if hpos : 0 < M.card then
        let S := cutArc M hpos (firstGreenArcIndex opt off)
        flipSet off (symmDiff {w} S)
      else
        flipNode off w
    else if e₁ ∈ cutEdges off then
      flipSet off (symmDiff (greenArcIncidentTo opt off e₂) {w})
    else
      flipSet off (symmDiff (greenArcIncidentTo opt off e₁) {w})
  else if e₁ ∉ cutEdges opt ∧ e₂ ∉ cutEdges opt then
    -- Case 2: OPT adds two new adjacent cut-edges e₁, e₂
    if (cutEdges off).card + 2 ≤ 2 * k then flipNode off w else off
  else
    -- Case 1: OPT shifts an existing cut-edge (the unique one in cutEdges opt)
    if (e₁ ∈ cutEdges opt ∧ e₁ ∈ cutEdges off) ∨ (e₂ ∈ cutEdges opt ∧ e₂ ∈ cutEdges off) then
      flipNode off w
    else
      off

/-- Continuation green-sector set $\Phi^t_*$ (`main.tex:485`), tracking the chosen branch of
$\{\Phi_0, \Phi_1\}$ across a single step where `OPT` flips `w` and `OFF` moves to `off'`. -/
def contGreenSectors (opt off : Coloring n) (w : ZMod n) (off' : Coloring n) : Finset (ZMod n) :=
  symmDiff (greenSectors opt off) (symmDiff {w} (diffSet off off'))

theorem potential_le_card_contGreenSectors {opt off off' : Coloring n} {w : ZMod n}
    (hsub : cutEdges off ⊆ cutEdges opt)
    (hsub' : cutEdges off' ⊆ cutEdges (flipNode opt w)) :
    potential (flipNode opt w) off' ≤ (contGreenSectors opt off w off').card := by
  have hoff' : off' = flipSet off (diffSet off off') := by
    funext v
    simp only [flipSet_apply, mem_diffSet_iff]
    cases h1 : off v <;> cases h2 : off' v <;> simp
  have hdiff : diffSet (flipNode opt w) off' =
      symmDiff (diffSet opt off) (symmDiff {w} (diffSet off off')) := by
    have h := diffSet_flipSet_flipSet opt off {w} (diffSet off off')
    rwa [← flipNode_eq_flipSet, ← hoff'] at h
  have hsame : sameSet (flipNode opt w) off' =
      symmDiff (sameSet opt off) (symmDiff {w} (diffSet off off')) := by
    have h := sameSet_flipSet_flipSet opt off {w} (diffSet off off')
    rwa [← flipNode_eq_flipSet, ← hoff'] at h
  have hcont_or : contGreenSectors opt off w off' = diffSet (flipNode opt w) off' ∨
      contGreenSectors opt off w off' = sameSet (flipNode opt w) off' := by
    unfold contGreenSectors
    rw [hdiff, hsame]
    rcases greenSectors_eq_diff_or_same_self hsub with h | h
    · left; rw [h]
    · right; rw [h]
  rw [potential_eq_min hsub']
  rcases hcont_or with h | h
  · rw [h]; exact min_le_left _ _
  · rw [h]; exact min_le_right _ _

omit [NeZero n] in
private lemma w_sub_one_ne_self (hn : 2 ≤ n) (w : ZMod n) : w - 1 ≠ w := by
  intro heq
  have h1 : (1 : ZMod n) = 0 := by
    have : w - (w - 1) = w - w := congrArg (w - ·) heq
    simpa using this
  have h1val : (1 : ZMod n).val = 1 := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using ZMod.val_one'' (by omega : n ≠ 1)
  rw [h1, ZMod.val_zero] at h1val
  omega

omit [NeZero n] in
private lemma card_symmDiff_pair_of_mem_notMem {C : Finset (ZMod n)} {a b : ZMod n}
    (hab : a ≠ b) (ha : a ∈ C) (hb : b ∉ C) :
    (symmDiff C {a, b}).card = C.card := by
  have heq : symmDiff C {a, b} = insert b (C.erase a) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases hxa : x = a
    · subst hxa; simp [ha, hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hb, Ne.symm hab]
      · simp [hxa, hxb]
  rw [heq, Finset.card_insert_of_notMem (by simp [hb]), Finset.card_erase_of_mem ha]
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

omit [NeZero n] in
private lemma card_symmDiff_pair_of_notMem_notMem {C : Finset (ZMod n)} {a b : ZMod n}
    (hab : a ≠ b) (ha : a ∉ C) (hb : b ∉ C) :
    (symmDiff C {a, b}).card = C.card + 2 := by
  have heq : symmDiff C {a, b} = insert a (insert b C) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · by_cases hxb : x = b
      · subst hxb; simp [hb, Ne.symm hab]
      · simp [hxa, hxb]
  rw [heq, Finset.card_insert_of_notMem (by simp [hab, ha]),
    Finset.card_insert_of_notMem hb]

omit [NeZero n] in
private lemma card_symmDiff_pair_of_mem_mem {C : Finset (ZMod n)} {a b : ZMod n}
    (hab : a ≠ b) (ha : a ∈ C) (hb : b ∈ C) :
    (symmDiff C {a, b}).card = C.card - 2 := by
  have heq : symmDiff C {a, b} = C \ {a, b} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨hx, hnot⟩)
      · exact h
      · rcases hx with rfl | rfl <;> exact absurd (by assumption) hnot
    · exact Or.inl
  have hsub : {a, b} ⊆ C := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]

/-- `offSingleStep` preserves `MaintainsCutInvariants` across every single-node recoloring of
`OPT` (`main.tex:475`). -/
theorem offSingleStep_maintainsCutInvariants (hn : 2 ≤ n) {k : ℕ}
    {opt off : Coloring n} (hinv : MaintainsCutInvariants k opt off) (w : ZMod n) :
    MaintainsCutInvariants k (flipNode opt w) (offSingleStep k opt off w) := by
  obtain ⟨hsub, hcard⟩ := hinv
  have hne : w - 1 ≠ w := w_sub_one_ne_self hn w
  have hcut_opt' : cutEdges (flipNode opt w) = symmDiff (cutEdges opt) {w - 1, w} :=
    cutEdges_flipNode hn opt w
  have heven_opt : Even (cutEdges opt).card := (isValidCutSet_iff _).mp (cutEdges_even opt)
  have heven_off : Even (cutEdges off).card := (isValidCutSet_iff _).mp (cutEdges_even off)
  unfold offSingleStep
  dsimp only
  split_ifs with hrem hnone hboth hMpos he1not hadd hroom hshift
  · -- Case 3a: OPT removes w-1, w; neither is in cutEdges off; OFF does nothing
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card - 2 := by
      rw [hcut_opt', card_symmDiff_pair_of_mem_mem hne hrem.1 hrem.2]
    have hlt : (cutEdges off).card < (cutEdges opt).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      exact hnone.1 (heq.symm ▸ hrem.1)
    rcases heven_opt with ⟨m₁, hm₁⟩; rcases heven_off with ⟨m₂, hm₂⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hcut_opt', Finset.mem_symmDiff]
      left
      refine ⟨hsub he, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hnone.1 he
      · exact hnone.2 he
    · omega
  · -- Case 3c: OPT removes w-1, w; both in cutEdges off; M = cutEdges opt \ cutEdges off nonempty
    set M := cutEdges opt \ cutEdges off
    set i := firstGreenArcIndex opt off
    set c_x := nthCutEdge M hMpos i
    set c_y := nthCutEdge M hMpos (i + 1)
    set S := cutArc M hMpos i
    obtain ⟨hcxM, hcyM, hcxy, _⟩ := firstGreenArc_spec hsub (Finset.card_pos.mp hMpos)
    have hcx_opt : c_x ∈ cutEdges opt := (Finset.mem_sdiff.mp hcxM).1
    have hcx_off : c_x ∉ cutEdges off := (Finset.mem_sdiff.mp hcxM).2
    have hcy_opt : c_y ∈ cutEdges opt := (Finset.mem_sdiff.mp hcyM).1
    have hcy_off : c_y ∉ cutEdges off := (Finset.mem_sdiff.mp hcyM).2
    have hcut_off' : cutEdges (flipSet off (symmDiff {w} S)) =
        symmDiff (symmDiff (cutEdges off) {w - 1, w}) {c_x, c_y} := by
      rw [← flipSet_flipSet, ← flipNode_eq_flipSet]
      have hS_cw : S = cwArc c_x c_y := cutArc_eq_cwArc M hMpos i
      rw [hS_cw, cutEdges_flipSet_cwArc _ hcxy, cutEdges_flipNode hn off w]
    have hcx_ne1 : c_x ≠ w - 1 := fun h ↦ hcx_off (h ▸ hboth.1)
    have hcx_ne2 : c_x ≠ w := fun h ↦ hcx_off (h ▸ hboth.2)
    have hcy_ne1 : c_y ≠ w - 1 := fun h ↦ hcy_off (h ▸ hboth.1)
    have hcy_ne2 : c_y ≠ w := fun h ↦ hcy_off (h ▸ hboth.2)
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card - 2 := by
      rw [hcut_opt', card_symmDiff_pair_of_mem_mem hne hrem.1 hrem.2]
    have hcx_not : c_x ∉ symmDiff (cutEdges off) {w - 1, w} := by
      rw [Finset.mem_symmDiff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hcy_not : c_y ∉ symmDiff (cutEdges off) {w - 1, w} := by
      rw [Finset.mem_symmDiff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hoff_card' : (cutEdges (flipSet off (symmDiff {w} S))).card = (cutEdges off).card := by
      rw [hcut_off', card_symmDiff_pair_of_notMem_notMem hcxy hcx_not hcy_not,
        card_symmDiff_pair_of_mem_mem hne hboth.1 hboth.2]
      have hge2 : 2 ≤ (cutEdges off).card := by
        have : ({w - 1, w} : Finset (ZMod n)).card ≤ (cutEdges off).card :=
          Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> [exact hboth.1; exact hboth.2])
        rw [Finset.card_pair hne] at this; exact this
      omega
    have hlt : (cutEdges off).card < (cutEdges opt).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      exact hcx_off (heq ▸ hcx_opt)
    rcases heven_opt with ⟨m₁, hm₁⟩; rcases heven_off with ⟨m₂, hm₂⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hcut_off'] at he
      rw [hcut_opt']
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with ⟨⟨he_off, hnot_w⟩ | ⟨hw, hnot_off⟩, hnot_xy⟩ | ⟨hxy, _⟩
      · exact Or.inl ⟨hsub he_off, hnot_w⟩
      · rcases hw with rfl | rfl <;> [exact absurd hboth.1 hnot_off; exact absurd hboth.2 hnot_off]
      · rcases hxy with rfl | rfl
        · exact Or.inl ⟨hcx_opt, by tauto⟩
        · exact Or.inl ⟨hcy_opt, by tauto⟩
    · omega
  · -- Case 3b: OPT removes w-1, w; both in cutEdges off; M = ∅ (cutEdges off = cutEdges opt)
    have hM0 : cutEdges opt \ cutEdges off = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq : cutEdges off = cutEdges opt := by
      ext e
      refine ⟨fun h ↦ hsub h, fun h ↦ ?_⟩
      by_contra hnot
      have : e ∈ cutEdges opt \ cutEdges off := Finset.mem_sdiff.mpr ⟨h, hnot⟩
      rw [hM0] at this; exact Finset.notMem_empty e this
    unfold MaintainsCutInvariants
    rw [cutEdges_flipNode hn off w, hcut_opt', heq]
    have hopt_card' : (symmDiff (cutEdges opt) {w - 1, w}).card = (cutEdges opt).card - 2 :=
      card_symmDiff_pair_of_mem_mem hne hrem.1 hrem.2
    refine ⟨Finset.Subset.rfl, ?_⟩
    rw [hopt_card']
    rw [heq] at hcard
    omega
  · -- Case 3d1: OPT removes w-1, w; w-1 ∈ cutEdges off, w ∉ cutEdges off
    have hw1_off : w - 1 ∈ cutEdges off := he1not
    have hw2_not : w ∉ cutEdges off := fun hw ↦ hboth ⟨hw1_off, hw⟩
    have he2M : w ∈ cutEdges opt \ cutEdges off := Finset.mem_sdiff.mpr ⟨hrem.2, hw2_not⟩
    obtain ⟨c_y, hcyM, hcy_ne2, _, hcut_arc⟩ := greenArcIncidentTo_spec hsub he2M
    have hcy_opt : c_y ∈ cutEdges opt := (Finset.mem_sdiff.mp hcyM).1
    have hcy_off : c_y ∉ cutEdges off := (Finset.mem_sdiff.mp hcyM).2
    have hcy_ne1 : c_y ≠ w - 1 := fun h ↦ hcy_off (h ▸ hw1_off)
    have hcut_off' : cutEdges (flipSet off (symmDiff (greenArcIncidentTo opt off w) {w})) =
        symmDiff (cutEdges off) {w - 1, c_y} := by
      rw [← flipSet_flipSet, ← flipNode_eq_flipSet, cutEdges_flipNode hn _ w, hcut_arc]
      ext e
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : e = w - 1
      · subst h1; simp [hw1_off, hne, hcy_ne1.symm]
      · by_cases h2 : e = w
        · subst h2; simp [hw2_not, Ne.symm hne, Ne.symm hcy_ne2]
        · by_cases h3 : e = c_y
          · subst h3; simp [hcy_off, hcy_ne1, hcy_ne2]
          · simp [h1, h2, h3]
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card - 2 := by
      rw [hcut_opt', card_symmDiff_pair_of_mem_mem hne hrem.1 hrem.2]
    have hoff_card' :
        (cutEdges (flipSet off (symmDiff (greenArcIncidentTo opt off w) {w}))).card =
          (cutEdges off).card := by
      rw [hcut_off', card_symmDiff_pair_of_mem_notMem hcy_ne1.symm hw1_off hcy_off]
    have hlt : (cutEdges off).card < (cutEdges opt).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      exact hw2_not (heq.symm ▸ hrem.2)
    rcases heven_opt with ⟨m₁, hm₁⟩; rcases heven_off with ⟨m₂, hm₂⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hcut_off'] at he
      rw [hcut_opt']
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with ⟨he_off, hnot_wy⟩ | ⟨hwy, hnot_off⟩
      · refine Or.inl ⟨hsub he_off, ?_⟩
        rintro (rfl | rfl)
        · exact hnot_wy (Or.inl rfl)
        · exact hw2_not he_off
      · rcases hwy with rfl | rfl
        · exact absurd hw1_off hnot_off
        · exact Or.inl ⟨hcy_opt, by tauto⟩
    · omega
  · -- Case 3d2: OPT removes w-1, w; w-1 ∉ cutEdges off, w ∈ cutEdges off
    have hw_off : w ∈ cutEdges off := by tauto
    have he1M : w - 1 ∈ cutEdges opt \ cutEdges off := Finset.mem_sdiff.mpr ⟨hrem.1, he1not⟩
    obtain ⟨c_y, hcyM, hcy_ne1, _, hcut_arc⟩ := greenArcIncidentTo_spec hsub he1M
    have hcy_opt : c_y ∈ cutEdges opt := (Finset.mem_sdiff.mp hcyM).1
    have hcy_off : c_y ∉ cutEdges off := (Finset.mem_sdiff.mp hcyM).2
    have hcy_ne2 : c_y ≠ w := fun h ↦ hcy_off (h ▸ hw_off)
    have hcut_off' : cutEdges (flipSet off (symmDiff (greenArcIncidentTo opt off (w - 1)) {w})) =
        symmDiff (cutEdges off) {w, c_y} := by
      rw [← flipSet_flipSet, ← flipNode_eq_flipSet, cutEdges_flipNode hn _ w, hcut_arc]
      ext e
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : e = w - 1
      · subst h1; simp [he1not, hne, Ne.symm hcy_ne1]
      · by_cases h2 : e = w
        · subst h2; simp [hw_off, Ne.symm hne, hcy_ne2.symm]
        · by_cases h3 : e = c_y
          · subst h3; simp [hcy_off, hcy_ne1, hcy_ne2]
          · simp [h1, h2, h3]
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card - 2 := by
      rw [hcut_opt', card_symmDiff_pair_of_mem_mem hne hrem.1 hrem.2]
    have hoff_card' :
        (cutEdges (flipSet off (symmDiff (greenArcIncidentTo opt off (w - 1)) {w}))).card =
          (cutEdges off).card := by
      rw [hcut_off', card_symmDiff_pair_of_mem_notMem hcy_ne2.symm hw_off hcy_off]
    have hlt : (cutEdges off).card < (cutEdges opt).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      exact he1not (heq.symm ▸ hrem.1)
    rcases heven_opt with ⟨m₁, hm₁⟩; rcases heven_off with ⟨m₂, hm₂⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hcut_off'] at he
      rw [hcut_opt']
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with ⟨he_off, hnot_wy⟩ | ⟨hwy, hnot_off⟩
      · refine Or.inl ⟨hsub he_off, ?_⟩
        rintro (rfl | rfl)
        · exact he1not he_off
        · exact hnot_wy (Or.inl rfl)
      · rcases hwy with rfl | rfl
        · exact absurd hw_off hnot_off
        · exact Or.inl ⟨hcy_opt, by tauto⟩
    · omega
  · -- Case 2a: OPT adds two cut-edges; |cutEdges off| + 2 ≤ 2k; OFF flips w
    have h1not : w - 1 ∉ cutEdges off := fun h ↦ hadd.1 (hsub h)
    have h2not : w ∉ cutEdges off := fun h ↦ hadd.2 (hsub h)
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card + 2 := by
      rw [hcut_opt', card_symmDiff_pair_of_notMem_notMem hne hadd.1 hadd.2]
    have hoff_card' : (cutEdges (flipNode off w)).card = (cutEdges off).card + 2 := by
      rw [cutEdges_flipNode hn off w, card_symmDiff_pair_of_notMem_notMem hne h1not h2not]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [cutEdges_flipNode hn off w] at he
      rw [hcut_opt']
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with ⟨he_off, hnot⟩ | ⟨hw, _⟩
      · exact Or.inl ⟨hsub he_off, hnot⟩
      · rcases hw with rfl | rfl
        · exact Or.inr ⟨Or.inl rfl, hadd.1⟩
        · exact Or.inr ⟨Or.inr rfl, hadd.2⟩
    · omega
  · -- Case 2b: OPT adds two cut-edges; |cutEdges off| + 2 > 2k (so = 2k); OFF does nothing
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card + 2 := by
      rw [hcut_opt', card_symmDiff_pair_of_notMem_notMem hne hadd.1 hadd.2]
    rcases heven_off with ⟨m₂, hm₂⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hcut_opt', Finset.mem_symmDiff]
      left
      refine ⟨hsub he, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hadd.1 (hsub he)
      · exact hadd.2 (hsub he)
    · omega
  · -- Case 1a: OPT shifts a cut-edge belonging to cutEdges off; OFF flips w
    rcases hshift with ⟨h1opt, h1off⟩ | ⟨h2opt, h2off⟩
    · have h2not_opt : w ∉ cutEdges opt := fun h2 ↦ hrem ⟨h1opt, h2⟩
      have h2not_off : w ∉ cutEdges off := fun h2 ↦ h2not_opt (hsub h2)
      have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card := by
        rw [hcut_opt', card_symmDiff_pair_of_mem_notMem hne h1opt h2not_opt]
      have hoff_card' : (cutEdges (flipNode off w)).card = (cutEdges off).card := by
        rw [cutEdges_flipNode hn off w, card_symmDiff_pair_of_mem_notMem hne h1off h2not_off]
      refine ⟨?_, ?_⟩
      · intro e he
        rw [cutEdges_flipNode hn off w] at he
        rw [hcut_opt']
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he with ⟨he_off, hnot⟩ | ⟨hw, hnot_off⟩
        · exact Or.inl ⟨hsub he_off, hnot⟩
        · rcases hw with rfl | rfl
          · exact absurd h1off hnot_off
          · exact Or.inr ⟨Or.inr rfl, h2not_opt⟩
      · omega
    · have h1not_opt : w - 1 ∉ cutEdges opt := fun h1 ↦ hrem ⟨h1, h2opt⟩
      have h1not_off : w - 1 ∉ cutEdges off := fun h1 ↦ h1not_opt (hsub h1)
      have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card := by
        rw [hcut_opt', Finset.pair_comm, card_symmDiff_pair_of_mem_notMem hne.symm h2opt h1not_opt]
      have hoff_card' : (cutEdges (flipNode off w)).card = (cutEdges off).card := by
        rw [cutEdges_flipNode hn off w, Finset.pair_comm,
          card_symmDiff_pair_of_mem_notMem hne.symm h2off h1not_off]
      refine ⟨?_, ?_⟩
      · intro e he
        rw [cutEdges_flipNode hn off w] at he
        rw [hcut_opt']
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he with ⟨he_off, hnot⟩ | ⟨hw, hnot_off⟩
        · exact Or.inl ⟨hsub he_off, hnot⟩
        · rcases hw with rfl | rfl
          · exact Or.inr ⟨Or.inl rfl, h1not_opt⟩
          · exact absurd h2off hnot_off
      · omega
  · -- Case 1b: OPT shifts a cut-edge not in cutEdges off; OFF does nothing
    have hcases : (w - 1 ∈ cutEdges opt ∧ w ∉ cutEdges opt) ∨
        (w - 1 ∉ cutEdges opt ∧ w ∈ cutEdges opt) := by tauto
    have hopt_card' : (cutEdges (flipNode opt w)).card = (cutEdges opt).card := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hcut_opt', card_symmDiff_pair_of_mem_notMem hne h1 h2]
      · rw [hcut_opt', Finset.pair_comm, card_symmDiff_pair_of_mem_notMem hne.symm h2 h1]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hcut_opt', Finset.mem_symmDiff]
      left
      refine ⟨hsub he, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hshift (Or.inl ⟨hsub he, he⟩)
      · exact hshift (Or.inr ⟨hsub he, he⟩)
    · omega

/-! ### Amortized cost lemmas (`lem:case1`, `lem:case2`, `lem:case3`, `cor:step`) -/

omit [NeZero n] in
private lemma card_symmDiff_singleton_le (A : Finset (ZMod n)) (w : ZMod n) :
    (symmDiff A {w}).card ≤ A.card + 1 := by
  calc (symmDiff A {w}).card ≤ (A ∪ {w}).card := Finset.card_le_card Finset.symmDiff_subset_union
    _ ≤ A.card + ({w} : Finset (ZMod n)).card := Finset.card_union_le A {w}
    _ = A.card + 1 := by simp

private lemma amortized_of_noop (opt off : Coloring n) (w : ZMod n) :
    (recolorCost off off : ℤ) +
        ((contGreenSectors opt off w off).card : ℤ) - (potential opt off : ℤ) ≤ 1 := by
  have hdiff : diffSet off off = ∅ := by ext v; simp [diffSet]
  have hcont : contGreenSectors opt off w off = symmDiff (greenSectors opt off) {w} := by
    unfold contGreenSectors
    rw [hdiff, ← Finset.bot_eq_empty, symmDiff_bot]
  rw [recolorCost_self, hcont, potential]
  have hle : (symmDiff (greenSectors opt off) {w}).card ≤ (greenSectors opt off).card + 1 :=
    card_symmDiff_singleton_le _ w
  omega

private lemma amortized_of_flipNode (opt off : Coloring n) (w : ZMod n) :
    (recolorCost off (flipNode off w) : ℤ) +
        ((contGreenSectors opt off w (flipNode off w)).card : ℤ) -
        (potential opt off : ℤ) ≤ 1 := by
  have hdiff : diffSet off (flipNode off w) = {w} := by
    rw [flipNode_eq_flipSet, diffSet_flipSet_self]
  have hcont : contGreenSectors opt off w (flipNode off w) = greenSectors opt off := by
    unfold contGreenSectors
    rw [hdiff, symmDiff_self, symmDiff_bot]
  rw [recolorCost_flipNode, hcont, potential]
  omega

private lemma amortized_of_greenSub (opt off : Coloring n) (w : ZMod n)
    {S : Finset (ZMod n)} (hS : S ⊆ greenSectors opt off) :
    (recolorCost off (flipSet off (symmDiff {w} S)) : ℤ) +
        ((contGreenSectors opt off w (flipSet off (symmDiff {w} S))).card : ℤ) -
        (potential opt off : ℤ) ≤ 1 := by
  have hrec : recolorCost off (flipSet off (symmDiff {w} S)) ≤ S.card + 1 := by
    rw [recolorCost_flipSet, symmDiff_comm]
    exact card_symmDiff_singleton_le S w
  have hdiff : diffSet off (flipSet off (symmDiff {w} S)) = symmDiff {w} S :=
    diffSet_flipSet_self off _
  have hcont : contGreenSectors opt off w (flipSet off (symmDiff {w} S)) =
      greenSectors opt off \ S := by
    unfold contGreenSectors
    rw [hdiff, ← symmDiff_assoc {w} {w} S, symmDiff_self, bot_symmDiff]
    ext v
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨hvS, hnot⟩)
      · exact h
      · exact absurd (hS hvS) hnot
    · exact Or.inl
  have hcard_sdiff : (greenSectors opt off \ S).card + S.card = (greenSectors opt off).card :=
    Finset.card_sdiff_add_card_eq_card hS
  rw [hcont, potential]
  omega

/-- **Lemma `lem:case1`** (`main.tex:491-494`): if `OPT` shifts a cut-edge by recoloring `w`,
then $\mathrm{OFF}^t_{\mathrm{REC}} + \Delta^t_* \phi \le 1$. -/
theorem lem_case1 {k : ℕ} {opt off : Coloring n} {w : ZMod n}
    (hshift : OptShiftsCutEdge opt w) :
    (recolorCost off (offSingleStep k opt off w) : ℤ) +
        ((contGreenSectors opt off w (offSingleStep k opt off w)).card : ℤ) -
        (potential opt off : ℤ) ≤ 1 := by
  have hnot_rem : ¬(w - 1 ∈ cutEdges opt ∧ w ∈ cutEdges opt) := by
    rintro ⟨h1, h2⟩; exact hshift (by simp [h1, h2])
  have hnot_add : ¬(w - 1 ∉ cutEdges opt ∧ w ∉ cutEdges opt) := by
    rintro ⟨h1, h2⟩; exact hshift (by simp [h1, h2])
  unfold offSingleStep
  dsimp only
  simp only [hnot_rem, hnot_add, ↓reduceIte]
  split_ifs
  · exact amortized_of_flipNode opt off w
  · exact amortized_of_noop opt off w

/-- **Lemma `lem:case2`** (`main.tex:585-588`): if `OPT` adds two new adjacent cut-edges by
recoloring `w`, then $\mathrm{OFF}^t_{\mathrm{REC}} + \Delta^t_* \phi \le 1$. -/
theorem lem_case2 {k : ℕ} {opt off : Coloring n} {w : ZMod n}
    (hadd : OptAddsTwoCutEdges opt w) :
    (recolorCost off (offSingleStep k opt off w) : ℤ) +
        ((contGreenSectors opt off w (offSingleStep k opt off w)).card : ℤ) -
        (potential opt off : ℤ) ≤ 1 := by
  unfold offSingleStep
  dsimp only
  simp only [hadd.1, hadd.2, not_false_eq_true, and_self, ↓reduceIte]
  split_ifs
  · exact amortized_of_flipNode opt off w
  · exact amortized_of_noop opt off w

/-- **Lemma `lem:case3`** (`main.tex:679-682`): if `OPT` removes two adjacent cut-edges by
recoloring `w`, then $\mathrm{OFF}^t_{\mathrm{REC}} + \Delta^t_* \phi \le 1$. -/
theorem lem_case3 {k : ℕ} {opt off : Coloring n} {w : ZMod n}
    (hsub : cutEdges off ⊆ cutEdges opt) (hrem : OptRemovesTwoCutEdges opt w) :
    (recolorCost off (offSingleStep k opt off w) : ℤ) +
        ((contGreenSectors opt off w (offSingleStep k opt off w)).card : ℤ) -
        (potential opt off : ℤ) ≤ 1 := by
  unfold offSingleStep
  dsimp only
  simp only [hrem.1, hrem.2, and_self, ↓reduceIte]
  split_ifs with hnone hboth hMpos he1in
  · exact amortized_of_noop opt off w
  · obtain ⟨_, _, _, hS⟩ := firstGreenArc_spec hsub (Finset.card_pos.mp hMpos)
    exact amortized_of_greenSub opt off w hS
  · exact amortized_of_flipNode opt off w
  · have hw2_not : w ∉ cutEdges off := fun hw ↦ hboth ⟨he1in, hw⟩
    have he2M : w ∈ cutEdges opt \ cutEdges off := Finset.mem_sdiff.mpr ⟨hrem.2, hw2_not⟩
    obtain ⟨_, _, _, hS, _⟩ := greenArcIncidentTo_spec hsub he2M
    have hcomm : symmDiff (greenArcIncidentTo opt off w) {w} =
        symmDiff {w} (greenArcIncidentTo opt off w) := symmDiff_comm _ _
    rw [hcomm]
    exact amortized_of_greenSub opt off w hS
  · have he1M : w - 1 ∈ cutEdges opt \ cutEdges off := Finset.mem_sdiff.mpr ⟨hrem.1, he1in⟩
    obtain ⟨_, _, _, hS, _⟩ := greenArcIncidentTo_spec hsub he1M
    have hcomm : symmDiff (greenArcIncidentTo opt off (w - 1)) {w} =
        symmDiff {w} (greenArcIncidentTo opt off (w - 1)) := symmDiff_comm _ _
    rw [hcomm]
    exact amortized_of_greenSub opt off w hS

/-- **Corollary `cor:step`** (`main.tex:819-822`): for every single-node recoloring step of `OPT`,
$\mathrm{OFF}^t_{\mathrm{REC}} + \Delta^t \phi \le 1 = \mathrm{OPT}^t_{\mathrm{REC}}$. -/
theorem cor_step (hn : 2 ≤ n) {k : ℕ} {opt off : Coloring n}
    (hinv : MaintainsCutInvariants k opt off) (w : ZMod n) :
    (recolorCost off (offSingleStep k opt off w) : ℤ) +
        (potential (flipNode opt w) (offSingleStep k opt off w) : ℤ) -
        (potential opt off : ℤ) ≤ 1 := by
  have hinv' := offSingleStep_maintainsCutInvariants hn hinv w
  have hle_cont :
      potential (flipNode opt w) (offSingleStep k opt off w) ≤
        (contGreenSectors opt off w (offSingleStep k opt off w)).card :=
    potential_le_card_contGreenSectors hinv.1 hinv'.1
  have hstar :
      (recolorCost off (offSingleStep k opt off w) : ℤ) +
          ((contGreenSectors opt off w (offSingleStep k opt off w)).card : ℤ) -
          (potential opt off : ℤ) ≤ 1 := by
    by_cases h1 : w - 1 ∈ cutEdges opt <;> by_cases h2 : w ∈ cutEdges opt
    · exact lem_case3 hinv.1 ⟨h1, h2⟩
    · exact lem_case1 (by simp [OptShiftsCutEdge, h1, h2])
    · exact lem_case1 (by simp [OptShiftsCutEdge, h1, h2])
    · exact lem_case2 ⟨h1, h2⟩
  omega

end PotentialAndStep

end Papers.arxiv_2602_10337

end
