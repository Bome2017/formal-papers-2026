module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Color Profiles, Repair Radii, and Chromatic Villainy

Core definitions and basic properties for chromatic villainy $B(G)$, weak villainy
$B_{\mathrm w}(G)$, common-palette weak villainy $\beta_k(G)$, and the $k$-fixing number
$F_k(G)$ on finite simple graphs.

## Main declarations

- `Papers.arxiv_2610_13556.profile`: labeled color multiplicity vector $\mathbf m(w)$ of a word
  $w : V \to C$.
- `Papers.arxiv_2610_13556.allProfiles`, `Papers.arxiv_2610_13556.feasibleProfilesOf`: the
  sets $\mathcal A_k(G)$ of all $k$-color profiles of size $|V(G)|$ and $\mathcal M_k(G)$ of
  profiles realized by proper $k$-colorings.
- `Papers.arxiv_2610_13556.wordClass`, `Papers.arxiv_2610_13556.properClassOf`: words
  $\mathcal W_{\mathbf m}(G)$ and proper colorings $\mathcal P_{\mathbf m}(G)$ of profile
  $\mathbf m$.
- `Papers.arxiv_2610_13556.minProperDist`, `Papers.arxiv_2610_13556.minProperDistWithProfile`:
  minimum Hamming distance from a word to any proper $k$-coloring or to one of prescribed profile.
- `Papers.arxiv_2610_13556.paletteRadius`, `Papers.arxiv_2610_13556.paletteWeakVillainy`,
  `Papers.arxiv_2610_13556.fixingNumber`, `Papers.arxiv_2610_13556.paletteDefect`: the
  common-palette profile radius $\rho_{G,k}(\mathbf a)$, common-palette weak villainy
  $\beta_k(G)$, $k$-fixing number $F_k(G)$, and defect $\varepsilon_k(G) = F_k(G) - \beta_k(G)$.
- `Papers.arxiv_2610_13556.repairRadiusOf`, `Papers.arxiv_2610_13556.villainy`,
  `Papers.arxiv_2610_13556.weakVillainy`: ordinary repair radius $R_{G,k}(\mathbf m)$ and
  intrinsic villainy parameters $B(G)$ and $B_{\mathrm w}(G)$.
- `Papers.arxiv_2610_13556.weakVillainy_le_villainy`,
  `Papers.arxiv_2610_13556.villainy_le_card`,
  `Papers.arxiv_2610_13556.paletteWeakVillainy_chromaticNumber`,
  `Papers.arxiv_2610_13556.feasible_profile_pos`: basic order, cardinality, palette-coincidence,
  and positive-multiplicity properties, plus exact evaluations on $K_3$ and $K_{1,2}$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - : `profile`, `allProfiles`, `feasibleProfilesOf`, `wordClass`,
    `properClassOf`.
  - : `repairRadiusOf`, `villainy`, `weakVillainy`,
    `weakVillainy_le_villainy`, `villainy_le_card`.
  - : `paletteRadius`, `paletteWeakVillainy`, `fixingNumber`,
    `paletteDefect`, `paletteWeakVillainy_chromaticNumber`, `paletteWeakVillainy_le_fixingNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section ProfilesAndRadii

/-- The **profile** $\mathbf m(w) = (|w^{-1}(X)|)_{X \in C}$ of a color assignment $w : V \to C$. -/
def profile {V C : Type*} [Fintype V] [DecidableEq C] (w : V → C) : C → ℕ :=
  fun c ↦ #(univ.filter fun v ↦ w v = c)

lemma profile_def {V C : Type*} [Fintype V] [DecidableEq C] (w : V → C) (c : C) :
    profile w c = #(univ.filter fun v ↦ w v = c) := rfl

/-- The sum of the coordinates of `profile w` equals `Fintype.card V`. -/
@[simp]
lemma sum_profile_eq_card {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (w : V → C) :
    ∑ c : C, profile w c = Fintype.card V := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset C))
    (f := w) (fun v _ ↦ mem_univ (w v))
  simpa [profile] using h.symm

/-- Reindexing vertices by an equivalence preserves word profiles. -/
lemma profile_comp_equiv {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq C]
    (e : W ≃ V) (w : V → C) : profile (w ∘ e) = profile w := by
  ext c
  simp only [profile_def, Function.comp_apply]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro v hv
    refine ⟨e.symm v, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply v⟩
    simpa using (mem_filter.mp hv).2

/-- Permuting color labels permutes the coordinates of `profile w`. -/
lemma profile_comp_perm {V C : Type*} [Fintype V] [DecidableEq C] (π : Equiv.Perm C) (w : V → C) :
    profile (π ∘ w) = fun c ↦ profile w (π.symm c) := by
  ext c
  simp only [profile_def, Function.comp_apply, Equiv.eq_symm_apply]

/-- The profile of `Sum.elim w₁ w₂` on `V ⊕ W` is the sum of the component profiles. -/
lemma profile_sumElim {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq C]
    (w₁ : V → C) (w₂ : W → C) :
    profile (Sum.elim w₁ w₂) = profile w₁ + profile w₂ := by
  ext c
  simp only [profile_def, Pi.add_apply, Finset.card_filter]
  rw [Fintype.sum_sum_type]
  rfl

/-- The finset $\mathcal A_k(G)$ of all $k$-color profiles whose coordinates sum to $|V(G)|$. -/
noncomputable def allProfiles {V : Type*} [Fintype V] (_G : SimpleGraph V) (k : ℕ) :
    Finset (Fin k → ℕ) := by
  classical
  exact (univ : Finset (V → Fin k)).image profile

@[simp]
lemma mem_allProfiles_iff_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (a : Fin k → ℕ) :
    a ∈ allProfiles G k ↔ ∃ w : V → Fin k, profile w = a := by
  classical
  simp [allProfiles]

/-- Every profile in `allProfiles G k` sums to `Fintype.card V`. -/
lemma sum_eq_card_of_mem_allProfiles {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {a : Fin k → ℕ} (ha : a ∈ allProfiles G k) : ∑ i : Fin k, a i = Fintype.card V := by
  obtain ⟨w, rfl⟩ := (mem_allProfiles_iff_exists G k a).mp ha
  exact sum_profile_eq_card w

/-- Conversely, any vector `a : Fin k → ℕ` summing to `Fintype.card V` lies in `allProfiles G k`. -/
lemma mem_allProfiles_of_sum_eq {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    {a : Fin k → ℕ} (hsum : ∑ i : Fin k, a i = Fintype.card V) : a ∈ allProfiles G k := by
  classical
  rw [mem_allProfiles_iff_exists]
  have hcard : Fintype.card (Σ i : Fin k, Fin (a i)) = Fintype.card V := by
    rw [Fintype.card_sigma]; simpa using hsum
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  refine ⟨fun v ↦ (e.symm v).1, funext fun i ↦ ?_⟩
  rw [profile_def]
  have hbij : (univ.filter fun v : V ↦ (e.symm v).1 = i).card = Fintype.card (Fin (a i)) := by
    refine Finset.card_bij (fun v hv ↦ ⟨(e.symm v).2.1, by
      have hi : (e.symm v).1 = i := (mem_filter.mp hv).2
      simpa [hi] using (e.symm v).2.2⟩) ?_ ?_ ?_
    · intro v _; exact mem_univ _
    · intro v₁ hv₁ v₂ hv₂ h
      have h1 : (e.symm v₁).1 = i := (mem_filter.mp hv₁).2
      have h2 : (e.symm v₂).1 = i := (mem_filter.mp hv₂).2
      have hvval : (e.symm v₁).2.1 = (e.symm v₂).2.1 := congrArg Fin.val h
      apply e.symm.injective
      rcases hv₁_eq : e.symm v₁ with ⟨i₁, j₁⟩
      rcases hv₂_eq : e.symm v₂ with ⟨i₂, j₂⟩
      rw [hv₁_eq] at h1 hvval
      rw [hv₂_eq] at h2 hvval
      subst h1 h2
      congr 1
      ext
      exact hvval
    · intro j _
      refine ⟨e ⟨i, j⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩, ?_⟩
      ext
      exact congrArg (fun p : Σ r : Fin k, Fin (a r) ↦ p.2.1) (e.symm_apply_apply ⟨i, j⟩)
  simpa using hbij

/-- Characterization of `allProfiles G k` as vectors summing to `Fintype.card V`. -/
lemma mem_allProfiles_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (a : Fin k → ℕ) :
    a ∈ allProfiles G k ↔ ∑ i : Fin k, a i = Fintype.card V :=
  ⟨sum_eq_card_of_mem_allProfiles, mem_allProfiles_of_sum_eq G⟩

/-- The finset $\mathcal M_k(G)$ of profiles realized by proper $k$-colorings of `G`. -/
noncomputable def feasibleProfilesOf {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Fin k → ℕ) := by
  classical
  exact (univ : Finset (G.Coloring (Fin k))).image
    (fun y : G.Coloring (Fin k) ↦ profile (y : V → Fin k))

@[simp]
lemma mem_feasibleProfilesOf_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (p : Fin k → ℕ) :
    p ∈ feasibleProfilesOf G k ↔ ∃ y : G.Coloring (Fin k), profile y = p := by
  classical
  simp [feasibleProfilesOf]

/-- Every feasible $k$-coloring profile belongs to `allProfiles G k`. -/
lemma feasibleProfilesOf_subset_allProfiles {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    feasibleProfilesOf G k ⊆ allProfiles G k := by
  intro p hp
  obtain ⟨y, rfl⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
  exact (mem_allProfiles_iff_exists G k _).mpr ⟨y, rfl⟩

/-- `feasibleProfilesOf G k` is nonempty if and only if `G.Colorable k`. -/
lemma feasibleProfilesOf_nonempty_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (feasibleProfilesOf G k).Nonempty ↔ G.Colorable k := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨y, _⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
    exact ⟨y⟩
  · rintro ⟨y⟩
    exact ⟨profile y, (mem_feasibleProfilesOf_iff G k _).mpr ⟨y, rfl⟩⟩

/-- Every feasible profile on `G.chromaticNumber.toNat` colors has strictly positive coordinates. -/
lemma feasible_profile_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : Fin G.chromaticNumber.toNat → ℕ}
    (hm : m ∈ feasibleProfilesOf G G.chromaticNumber.toNat) (i : Fin G.chromaticNumber.toNat) :
    1 ≤ m i := by
  obtain ⟨y, rfl⟩ := (mem_feasibleProfilesOf_iff G _ m).mp hm
  by_contra hlt
  have hzero : profile y i = 0 := Nat.eq_zero_of_not_pos hlt
  have hnone : ∀ v : V, y v ≠ i := by
    intro v hv
    have hmem : v ∈ univ.filter fun u ↦ y u = i := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [profile_def, Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    exact notMem_empty v hmem
  have hkpos : 0 < G.chromaticNumber.toNat := Fin.pos i
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  rw [Nat.succ_eq_add_one] at hk'
  have hi_lt : i.1 < k' + 1 := by have := i.2; omega
  let drop : {c : Fin G.chromaticNumber.toNat // c ≠ i} → Fin k' := fun c ↦
    ⟨if c.1.1 < i.1 then c.1.1 else c.1.1 - 1, by
      have hc2 : c.1.1 < k' + 1 := hk' ▸ c.1.2
      have hne : c.1.1 ≠ i.1 := Fin.val_ne_of_ne c.2
      split_ifs <;> omega⟩
  have hdrop_inj : Function.Injective drop := by
    intro ⟨c₁, hc1⟩ ⟨c₂, hc2⟩ heq
    have hne1 : c₁.1 ≠ i.1 := Fin.val_ne_of_ne hc1
    have hne2 : c₂.1 ≠ i.1 := Fin.val_ne_of_ne hc2
    have hval := congrArg Fin.val heq
    change (if c₁.1 < i.1 then c₁.1 else c₁.1 - 1) =
      (if c₂.1 < i.1 then c₂.1 else c₂.1 - 1) at hval
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · simp only [h1, h2, ↓reduceIte] at hval; exact Subtype.ext (Fin.ext hval)
    · simp only [h1, not_lt.mpr h2.le, ↓reduceIte] at hval; omega
    · simp only [not_lt.mpr h1.le, h2, ↓reduceIte] at hval; omega
    · simp only [not_lt.mpr h1.le, not_lt.mpr h2.le, ↓reduceIte] at hval
      exact Subtype.ext (Fin.ext (by dsimp only; omega))
  let y' : G.Coloring (Fin k') :=
    Coloring.mk (fun v ↦ drop ⟨y v, hnone v⟩) fun {u v} huv hadj ↦
      y.valid huv (congrArg Subtype.val (hdrop_inj hadj))
  have hle : G.chromaticNumber ≤ k' := y'.colorable.chromaticNumber_le.trans_eq (by simp)
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hcast : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat hne_top
  rw [← hcast, hk'] at hle
  exact Nat.not_succ_le_self k' (Nat.cast_le.mp hle)

/-- The finset $\mathcal W_{\mathbf a}(G)$ of all words $w : V \to \mathrm{Fin}\, k$ with profile
`a`. -/
noncomputable def wordClass {V : Type*} [Fintype V] (_G : SimpleGraph V) (k : ℕ)
    (a : Fin k → ℕ) : Finset (V → Fin k) := by
  classical
  exact (univ : Finset (V → Fin k)).filter fun w ↦ profile w = a

@[simp]
lemma mem_wordClass_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (a : Fin k → ℕ)
    (w : V → Fin k) :
    w ∈ wordClass G k a ↔ profile w = a := by
  classical
  simp [wordClass]

/-- `wordClass G k a` is nonempty whenever `a ∈ allProfiles G k`. -/
lemma wordClass_nonempty_of_mem_allProfiles {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {a : Fin k → ℕ} (ha : a ∈ allProfiles G k) : (wordClass G k a).Nonempty := by
  obtain ⟨w, hw⟩ := (mem_allProfiles_iff_exists G k a).mp ha
  exact ⟨w, (mem_wordClass_iff G k a w).mpr hw⟩

/-- The finset $\mathcal P_{\mathbf p}(G)$ of proper $k$-colorings of `G` with profile `p`. -/
noncomputable def properClassOf {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (p : Fin k → ℕ) : Finset (G.Coloring (Fin k)) := by
  classical
  exact (univ : Finset (G.Coloring (Fin k))).filter fun y ↦ profile y = p

@[simp]
lemma mem_properClassOf_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (p : Fin k → ℕ) (y : G.Coloring (Fin k)) :
    y ∈ properClassOf G k p ↔ profile y = p := by
  classical
  simp [properClassOf]

/-- `properClassOf G k p` is nonempty whenever `p ∈ feasibleProfilesOf G k`. -/
lemma properClassOf_nonempty_of_mem_feasibleProfilesOf {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {p : Fin k → ℕ}
    (hp : p ∈ feasibleProfilesOf G k) : (properClassOf G k p).Nonempty := by
  obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
  exact ⟨y, (mem_properClassOf_iff G k p y).mpr hy⟩

/-- Minimum Hamming distance from a word `w : V → Fin k` to a proper $k$-coloring of `G`
(totalized to `0` when `G` is not $k$-colorable). -/
noncomputable def minProperDist {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) : ℕ := by
  classical
  exact ((univ : Finset (G.Coloring (Fin k))).inf fun y ↦ (hammingDist w y : WithTop ℕ)).getD 0

/-- Minimum Hamming distance from `w` to a proper $k$-coloring of `G` having profile `p`
(totalized to `0` when `properClassOf G k p` is empty). -/
noncomputable def minProperDistWithProfile {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (p : Fin k → ℕ) (w : V → Fin k) : ℕ := by
  classical
  exact ((properClassOf G k p).inf fun y ↦ (hammingDist w y : WithTop ℕ)).getD 0

private lemma finset_inf_withTop_getD_eq_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) :
    (s.inf fun x ↦ (f x : WithTop ℕ)).getD 0 = s.inf' hs f := by
  have h1 : (s.inf fun x ↦ (f x : WithTop ℕ)) = ((s.inf' hs f : ℕ) : WithTop ℕ) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a t ha ht ih =>
      rw [Finset.inf_cons, Finset.inf'_cons, ih]
      rfl
  rw [h1]
  rfl

private lemma minProperDist_eq_inf' {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) (w : V → Fin k) :
    minProperDist G k w =
      (univ : Finset (G.Coloring (Fin k))).inf'
        (let ⟨y⟩ := hc; ⟨y, mem_univ y⟩) (fun y ↦ hammingDist w y) := by
  classical
  obtain ⟨y₀⟩ := hc
  have hne : (univ : Finset (G.Coloring (Fin k))).Nonempty := ⟨y₀, mem_univ y₀⟩
  exact finset_inf_withTop_getD_eq_inf' univ hne _

private lemma minProperDist_eq_zero_of_not_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hnc : ¬ G.Colorable k) (w : V → Fin k) :
    minProperDist G k w = 0 := by
  classical
  have hemp : (univ : Finset (G.Coloring (Fin k))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro y _; exact hnc ⟨y⟩
  simp only [minProperDist, hemp, Finset.inf_empty]
  rfl

private lemma minProperDistWithProfile_eq_inf' {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf G k) (w : V → Fin k) :
    minProperDistWithProfile G k p w =
      (properClassOf G k p).inf'
        (properClassOf_nonempty_of_mem_feasibleProfilesOf hp) (fun y ↦ hammingDist w y) := by
  classical
  have hne := properClassOf_nonempty_of_mem_feasibleProfilesOf hp
  exact finset_inf_withTop_getD_eq_inf' _ hne _

/-- When `p ∉ feasibleProfilesOf G k`, `minProperDistWithProfile G k p w = 0` by totalization. -/
lemma minProperDistWithProfile_eq_zero_of_not_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {p : Fin k → ℕ} (hnf : p ∉ feasibleProfilesOf G k)
    (w : V → Fin k) :
    minProperDistWithProfile G k p w = 0 := by
  classical
  have hemp : properClassOf G k p = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
    exact hnf ((mem_feasibleProfilesOf_iff G k p).mpr ⟨y, (mem_properClassOf_iff G k p y).mp hy⟩)
  simp only [minProperDistWithProfile, hemp, Finset.inf_empty]
  rfl

/-- When `G` is $k$-colorable, `minProperDist G k w` is bounded by `hammingDist w y` for every
proper $k$-coloring `y`. -/
lemma minProperDist_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (w : V → Fin k) (y : G.Coloring (Fin k)) :
    minProperDist G k w ≤ hammingDist w y := by
  rw [minProperDist_eq_inf' ⟨y⟩ w]
  exact Finset.inf'_le _ (mem_univ y)

/-- When `G` is $k$-colorable, there exists a proper $k$-coloring `y` achieving
`minProperDist G k w`. -/
lemma exists_coloring_hammingDist_eq_minProperDist {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hc : G.Colorable k) (w : V → Fin k) :
    ∃ y : G.Coloring (Fin k), hammingDist w y = minProperDist G k w := by
  classical
  obtain ⟨y₀⟩ := hc
  have hne : (univ : Finset (G.Coloring (Fin k))).Nonempty := ⟨y₀, mem_univ y₀⟩
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' hne (fun y : G.Coloring (Fin k) ↦ hammingDist w y)
  exact ⟨y, hy.symm.trans (minProperDist_eq_inf' ⟨y₀⟩ w).symm⟩

/-- When `y ∈ properClassOf G k p`, `minProperDistWithProfile G k p w ≤ hammingDist w y`. -/
lemma minProperDistWithProfile_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Fin k → ℕ} (w : V → Fin k) {y : G.Coloring (Fin k)} (hy : y ∈ properClassOf G k p) :
    minProperDistWithProfile G k p w ≤ hammingDist w y := by
  have hp : p ∈ feasibleProfilesOf G k :=
    (mem_feasibleProfilesOf_iff G k p).mpr ⟨y, (mem_properClassOf_iff G k p y).mp hy⟩
  rw [minProperDistWithProfile_eq_inf' hp w]
  exact Finset.inf'_le _ hy

/-- When `p ∈ feasibleProfilesOf G k`, there exists `y ∈ properClassOf G k p` achieving
`minProperDistWithProfile G k p w`. -/
lemma exists_properClassOf_hammingDist_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf G k) (w : V → Fin k) :
    ∃ y ∈ properClassOf G k p, hammingDist w y = minProperDistWithProfile G k p w := by
  have hne := properClassOf_nonempty_of_mem_feasibleProfilesOf hp
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hne
    (fun y : G.Coloring (Fin k) ↦ hammingDist w y)
  exact ⟨y, hy, heq.symm.trans (minProperDistWithProfile_eq_inf' hp w).symm⟩

/-- `minProperDist G k w ≤ minProperDistWithProfile G k p w` whenever
`p ∈ feasibleProfilesOf G k`. -/
lemma minProperDist_le_minProperDistWithProfile {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf G k) (w : V → Fin k) :
    minProperDist G k w ≤ minProperDistWithProfile G k p w := by
  obtain ⟨y, _, hy⟩ := exists_properClassOf_hammingDist_eq hp w
  rw [← hy]
  exact minProperDist_le w y

/-- Common-palette weak repair radius $\rho_{G,k}(\mathbf a)$ of profile `a`. -/
noncomputable def paletteRadius {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (a : Fin k → ℕ) : ℕ :=
  (wordClass G k a).sup (minProperDist G k)

/-- Common-palette weak villainy $\beta_k(G) = \max_{\mathbf p \in \mathcal M_k(G)}
\rho_{G,k}(\mathbf p)$. -/
noncomputable def paletteWeakVillainy {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (feasibleProfilesOf G k).sup (paletteRadius G k)

/-- The $k$-fixing number $F_k(G) = \max_{\mathbf a \in \mathcal A_k(G)} \rho_{G,k}(\mathbf a)$
of Garnero et al. -/
noncomputable def fixingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (allProfiles G k).sup (paletteRadius G k)

/-- The palette defect $\varepsilon_k(G) = F_k(G) - \beta_k(G)$. -/
noncomputable def paletteDefect {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  fixingNumber G k - paletteWeakVillainy G k

/-- Ordinary repair radius $R_{G,k}(\mathbf m)$ of profile `m` on $k$ colors. -/
noncomputable def repairRadiusOf {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (m : Fin k → ℕ) : ℕ :=
  (wordClass G k m).sup (minProperDistWithProfile G k m)

/-- The **chromatic villainy** $B(G)$ of a finite simple graph `G` (`0` on the empty graph). -/
noncomputable def villainy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact if IsEmpty V then 0
  else (feasibleProfilesOf G G.chromaticNumber.toNat).sup
    (repairRadiusOf G G.chromaticNumber.toNat)

/-- The **weak chromatic villainy** $B_{\mathrm w}(G)$ of a finite simple graph `G` (`0` on the
empty graph). -/
noncomputable def weakVillainy {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact if IsEmpty V then 0
  else (feasibleProfilesOf G G.chromaticNumber.toNat).sup
    (paletteRadius G G.chromaticNumber.toNat)

/-! ### Basic bounds and equivalences -/

lemma villainy_eq_sup_of_chromaticNumber_toNat {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : G.chromaticNumber.toNat = k) :
    villainy G = (feasibleProfilesOf G k).sup (repairRadiusOf G k) := by
  classical
  subst hk
  simp [villainy, not_isEmpty_of_nonempty]

lemma weakVillainy_eq_sup_of_chromaticNumber_toNat {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : G.chromaticNumber.toNat = k) :
    weakVillainy G = (feasibleProfilesOf G k).sup (paletteRadius G k) := by
  classical
  subst hk
  simp [weakVillainy, not_isEmpty_of_nonempty]

lemma minProperDist_le_paletteRadius {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {w : V → Fin k} :
    minProperDist G k w ≤ paletteRadius G k (profile w) :=
  Finset.le_sup ((mem_wordClass_iff G k (profile w) w).mpr rfl)

lemma minProperDistWithProfile_le_repairRadiusOf {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {w : V → Fin k} :
    minProperDistWithProfile G k (profile w) w ≤ repairRadiusOf G k (profile w) :=
  Finset.le_sup ((mem_wordClass_iff G k (profile w) w).mpr rfl)

lemma paletteRadius_le_paletteWeakVillainy {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf G k) :
    paletteRadius G k p ≤ paletteWeakVillainy G k :=
  Finset.le_sup hp

lemma paletteRadius_le_fixingNumber {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {a : Fin k → ℕ} (ha : a ∈ allProfiles G k) :
    paletteRadius G k a ≤ fixingNumber G k :=
  Finset.le_sup ha

/-- $\beta_k(G) \le F_k(G)$ for every graph and palette size $k$. -/
theorem paletteWeakVillainy_le_fixingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    paletteWeakVillainy G k ≤ fixingNumber G k :=
  Finset.sup_mono (feasibleProfilesOf_subset_allProfiles G k)

/-- `minProperDist G k w ≤ fixingNumber G k` for every word `w`. -/
lemma minProperDist_le_fixingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) :
    minProperDist G k w ≤ fixingNumber G k :=
  le_trans minProperDist_le_paletteRadius
    (paletteRadius_le_fixingNumber ((mem_allProfiles_iff_exists G k _).mpr ⟨w, rfl⟩))

/-- `minProperDist G k w ≤ Fintype.card V` for every word `w`. -/
lemma minProperDist_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) :
    minProperDist G k w ≤ Fintype.card V := by
  by_cases hc : G.Colorable k
  · obtain ⟨y⟩ := hc
    exact (minProperDist_le w y).trans hammingDist_le_card_fintype
  · rw [minProperDist_eq_zero_of_not_colorable hc w]
    exact Nat.zero_le _

/-- `fixingNumber G k ≤ Fintype.card V`. -/
theorem fixingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    fixingNumber G k ≤ Fintype.card V :=
  Finset.sup_le fun _ _ ↦ Finset.sup_le fun w _ ↦ minProperDist_le_card G k w

/-- `repairRadiusOf G k m ≤ Fintype.card V`. -/
lemma repairRadiusOf_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (m : Fin k → ℕ) :
    repairRadiusOf G k m ≤ Fintype.card V := by
  refine Finset.sup_le fun w _ ↦ ?_
  by_cases hp : m ∈ feasibleProfilesOf G k
  · obtain ⟨y, _, hy⟩ := exists_properClassOf_hammingDist_eq hp w
    rw [← hy]
    exact hammingDist_le_card_fintype
  · rw [minProperDistWithProfile_eq_zero_of_not_mem hp w]
    exact Nat.zero_le _

/-- For every feasible profile `p`, `paletteRadius G k p ≤ repairRadiusOf G k p`. -/
lemma paletteRadius_le_repairRadiusOf {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf G k) :
    paletteRadius G k p ≤ repairRadiusOf G k p := by
  refine Finset.sup_le fun w hw ↦ ?_
  exact le_trans (minProperDist_le_minProperDistWithProfile hp w) (Finset.le_sup hw)

/-- Weak villainy is always at most ordinary villainy: $B_{\mathrm w}(G) \le B(G)$. -/
theorem weakVillainy_le_villainy {V : Type*} [Fintype V] (G : SimpleGraph V) :
    weakVillainy G ≤ villainy G := by
  classical
  simp only [weakVillainy, villainy]
  split_ifs with hemp
  · exact le_rfl
  · refine Finset.sup_le fun p hp ↦ ?_
    exact le_trans (paletteRadius_le_repairRadiusOf hp) (Finset.le_sup hp)

/-- Ordinary villainy is at most the order of the graph: $B(G) \le |V(G)|$. -/
theorem villainy_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    villainy G ≤ Fintype.card V := by
  classical
  simp only [villainy]
  split_ifs with hemp
  · exact Nat.zero_le _
  · exact Finset.sup_le fun p _ ↦ repairRadiusOf_le_card G _ p

/-- Weak villainy is at most the order of the graph: $B_{\mathrm w}(G) \le |V(G)|$. -/
theorem weakVillainy_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    weakVillainy G ≤ Fintype.card V :=
  (weakVillainy_le_villainy G).trans (villainy_le_card G)

/-- On any nonempty finite graph, $\beta_{\chi(G)}(G) = B_{\mathrm w}(G)$. -/
theorem paletteWeakVillainy_chromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Nonempty V] :
    paletteWeakVillainy G G.chromaticNumber.toNat = weakVillainy G :=
  (weakVillainy_eq_sup_of_chromaticNumber_toNat G rfl).symm

/-- Permuting color labels preserves `minProperDist`. -/
lemma minProperDist_comp_perm {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (π : Equiv.Perm (Fin k)) (w : V → Fin k) :
    minProperDist G k (π ∘ w) = minProperDist G k w := by
  by_cases hc : G.Colorable k
  · apply le_antisymm
    · obtain ⟨y, hy⟩ := exists_coloring_hammingDist_eq_minProperDist hc w
      let y' : G.Coloring (Fin k) := Coloring.mk (fun v ↦ π (y v)) fun huv ↦
        π.injective.ne (y.valid huv)
      calc minProperDist G k (π ∘ w)
          ≤ hammingDist (π ∘ w) y' := minProperDist_le (π ∘ w) y'
        _ = hammingDist w y := hammingDist_comp (fun _ ↦ π) (fun _ ↦ π.injective)
        _ = minProperDist G k w := hy
    · obtain ⟨y', hy'⟩ := exists_coloring_hammingDist_eq_minProperDist hc (π ∘ w)
      let y : G.Coloring (Fin k) := Coloring.mk (fun v ↦ π.symm (y' v)) fun huv ↦
        π.symm.injective.ne (y'.valid huv)
      have hcomp_eq : (fun v ↦ π.symm ((π ∘ w) v)) = w := by ext v; simp
      calc minProperDist G k w
          ≤ hammingDist w y := minProperDist_le w y
        _ = hammingDist (π ∘ w) y' := by
            have h := hammingDist_comp (fun _ ↦ π.symm) (fun _ ↦ π.symm.injective)
              (x := π ∘ w) (y := y')
            change hammingDist (fun v ↦ π.symm ((π ∘ w) v)) y = hammingDist (π ∘ w) y' at h
            rw [hcomp_eq] at h
            exact h
        _ = minProperDist G k (π ∘ w) := hy'
  · rw [minProperDist_eq_zero_of_not_colorable hc, minProperDist_eq_zero_of_not_colorable hc]

/-- Permuting color labels preserves `paletteRadius`. -/
lemma paletteRadius_comp_perm {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (π : Equiv.Perm (Fin k)) (a : Fin k → ℕ) :
    paletteRadius G k (fun c ↦ a (π.symm c)) = paletteRadius G k a := by
  apply le_antisymm
  · refine Finset.sup_le fun w hw ↦ ?_
    have hw' : π.symm ∘ w ∈ wordClass G k a := by
      rw [mem_wordClass_iff, profile_comp_perm]
      ext c
      have h := congrFun ((mem_wordClass_iff G k _ w).mp hw) (π c)
      simpa using h
    calc minProperDist G k w
        = minProperDist G k (π.symm ∘ w) := (minProperDist_comp_perm G k π.symm w).symm
      _ ≤ paletteRadius G k a := Finset.le_sup hw'
  · refine Finset.sup_le fun w hw ↦ ?_
    have hw' : π ∘ w ∈ wordClass G k (fun c ↦ a (π.symm c)) := by
      rw [mem_wordClass_iff, profile_comp_perm]
      ext c
      exact congrFun ((mem_wordClass_iff G k a w).mp hw) (π.symm c)
    calc minProperDist G k w
        = minProperDist G k (π ∘ w) := (minProperDist_comp_perm G k π w).symm
      _ ≤ paletteRadius G k (fun c ↦ a (π.symm c)) := Finset.le_sup hw'

/-- Graph isomorphisms preserve `minProperDist`. -/
lemma Iso.minProperDist_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (w : W → Fin k) :
    minProperDist G k (w ∘ e) = minProperDist H k w := by
  by_cases hcH : H.Colorable k
  · have hcG : G.Colorable k := hcH.of_hom e.toHom
    apply le_antisymm
    · obtain ⟨yH, hyH⟩ := exists_coloring_hammingDist_eq_minProperDist hcH w
      let yG : G.Coloring (Fin k) := yH.comp e.toHom
      calc minProperDist G k (w ∘ e)
          ≤ hammingDist (w ∘ e) yG := minProperDist_le _ _
        _ = hammingDist w yH := Equiv.hammingDist_comp e.toEquiv w yH
        _ = minProperDist H k w := hyH
    · obtain ⟨yG, hyG⟩ := exists_coloring_hammingDist_eq_minProperDist hcG (w ∘ e)
      let yH : H.Coloring (Fin k) := yG.comp e.symm.toHom
      calc minProperDist H k w
          ≤ hammingDist w yH := minProperDist_le _ _
        _ = hammingDist (w ∘ e) yG := by
            have h := Equiv.hammingDist_comp e.toEquiv w yH
            have heq : (yH : W → Fin k) ∘ e.toEquiv = yG := by
              ext v; simp [yH]
            rw [heq] at h
            exact h.symm
        _ = minProperDist G k (w ∘ e) := hyG
  · have hcG : ¬ G.Colorable k := fun h ↦ hcH (h.of_hom e.symm.toHom)
    rw [minProperDist_eq_zero_of_not_colorable hcG, minProperDist_eq_zero_of_not_colorable hcH]

/-- Graph isomorphisms preserve `paletteRadius`. -/
lemma Iso.paletteRadius_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (a : Fin k → ℕ) :
    paletteRadius G k a = paletteRadius H k a := by
  apply le_antisymm
  · refine Finset.sup_le fun wG hwG ↦ ?_
    have hwH : wG ∘ e.symm ∈ wordClass H k a := by
      rw [mem_wordClass_iff]
      exact (profile_comp_equiv e.symm.toEquiv wG).trans ((mem_wordClass_iff G k a wG).mp hwG)
    have hcomp : (wG ∘ e.symm) ∘ e = wG := by ext v; simp
    calc minProperDist G k wG
        = minProperDist G k ((wG ∘ e.symm) ∘ e) := by rw [hcomp]
      _ = minProperDist H k (wG ∘ e.symm) := Iso.minProperDist_eq e k _
      _ ≤ paletteRadius H k a := Finset.le_sup hwH
  · refine Finset.sup_le fun wH hwH ↦ ?_
    have hwG : wH ∘ e ∈ wordClass G k a := by
      rw [mem_wordClass_iff]
      exact (profile_comp_equiv e.toEquiv wH).trans ((mem_wordClass_iff H k a wH).mp hwH)
    calc minProperDist H k wH
        = minProperDist G k (wH ∘ e) := (Iso.minProperDist_eq e k wH).symm
      _ ≤ paletteRadius G k a := Finset.le_sup hwG

/-- Graph isomorphisms preserve `feasibleProfilesOf`. -/
lemma Iso.feasibleProfilesOf_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    feasibleProfilesOf G k = feasibleProfilesOf H k := by
  ext p
  simp only [mem_feasibleProfilesOf_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.comp e.symm.toHom, ?_⟩
    exact profile_comp_equiv e.symm.toEquiv y
  · rintro ⟨y, rfl⟩
    refine ⟨y.comp e.toHom, ?_⟩
    exact profile_comp_equiv e.toEquiv y

/-- Graph isomorphisms preserve `paletteWeakVillainy`. -/
theorem Iso.paletteWeakVillainy_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    paletteWeakVillainy G k = paletteWeakVillainy H k := by
  simp only [paletteWeakVillainy, Iso.feasibleProfilesOf_eq e k]
  refine Finset.sup_congr rfl fun p _ ↦ Iso.paletteRadius_eq e k p

/-- Graph isomorphisms preserve `fixingNumber`. -/
theorem Iso.fixingNumber_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    fixingNumber G k = fixingNumber H k := by
  have hall : allProfiles G k = allProfiles H k := by
    ext a
    simp only [mem_allProfiles_iff, Fintype.card_congr e.toEquiv]
  simp only [fixingNumber, hall]
  refine Finset.sup_congr rfl fun a _ ↦ Iso.paletteRadius_eq e k a

/-- Graph isomorphisms preserve `repairRadiusOf`. -/
lemma Iso.repairRadiusOf_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (m : Fin k → ℕ) :
    repairRadiusOf G k m = repairRadiusOf H k m := by
  have hdist : ∀ w : W → Fin k,
      minProperDistWithProfile G k m (w ∘ e) = minProperDistWithProfile H k m w := by
    intro w
    by_cases hp : m ∈ feasibleProfilesOf H k
    · have hpG : m ∈ feasibleProfilesOf G k := (Iso.feasibleProfilesOf_eq e k).symm ▸ hp
      apply le_antisymm
      · obtain ⟨yH, hyH, hEq⟩ := exists_properClassOf_hammingDist_eq hp w
        let yG : G.Coloring (Fin k) := yH.comp e.toHom
        have hyG : yG ∈ properClassOf G k m := by
          rw [mem_properClassOf_iff]
          exact (profile_comp_equiv e.toEquiv yH).trans ((mem_properClassOf_iff H k m yH).mp hyH)
        calc minProperDistWithProfile G k m (w ∘ e)
            ≤ hammingDist (w ∘ e) yG := minProperDistWithProfile_le _ hyG
          _ = hammingDist w yH := Equiv.hammingDist_comp e.toEquiv w yH
          _ = minProperDistWithProfile H k m w := hEq
      · obtain ⟨yG, hyG, hEq⟩ := exists_properClassOf_hammingDist_eq hpG (w ∘ e)
        let yH : H.Coloring (Fin k) := yG.comp e.symm.toHom
        have hyH : yH ∈ properClassOf H k m := by
          rw [mem_properClassOf_iff]
          exact (profile_comp_equiv e.symm.toEquiv yG).trans
            ((mem_properClassOf_iff G k m yG).mp hyG)
        calc minProperDistWithProfile H k m w
            ≤ hammingDist w yH := minProperDistWithProfile_le _ hyH
          _ = hammingDist (w ∘ e) yG := by
              have h := Equiv.hammingDist_comp e.toEquiv w yH
              have heq : (yH : W → Fin k) ∘ e.toEquiv = yG := by ext v; simp [yH]
              rw [heq] at h; exact h.symm
          _ = minProperDistWithProfile G k m (w ∘ e) := hEq
    · have hpG : m ∉ feasibleProfilesOf G k := by rwa [Iso.feasibleProfilesOf_eq e k]
      rw [minProperDistWithProfile_eq_zero_of_not_mem hpG,
        minProperDistWithProfile_eq_zero_of_not_mem hp]
  apply le_antisymm
  · refine Finset.sup_le fun wG hwG ↦ ?_
    have hwH : wG ∘ e.symm ∈ wordClass H k m := by
      rw [mem_wordClass_iff]
      exact (profile_comp_equiv e.symm.toEquiv wG).trans ((mem_wordClass_iff G k m wG).mp hwG)
    have hcomp : (wG ∘ e.symm) ∘ e = wG := by ext v; simp
    calc minProperDistWithProfile G k m wG
        = minProperDistWithProfile G k m ((wG ∘ e.symm) ∘ e) := by rw [hcomp]
      _ = minProperDistWithProfile H k m (wG ∘ e.symm) := hdist _
      _ ≤ repairRadiusOf H k m := Finset.le_sup hwH
  · refine Finset.sup_le fun wH hwH ↦ ?_
    have hwG : wH ∘ e ∈ wordClass G k m := by
      rw [mem_wordClass_iff]
      exact (profile_comp_equiv e.toEquiv wH).trans ((mem_wordClass_iff H k m wH).mp hwH)
    calc minProperDistWithProfile H k m wH
        = minProperDistWithProfile G k m (wH ∘ e) := (hdist wH).symm
      _ ≤ repairRadiusOf G k m := Finset.le_sup hwG

private lemma Iso.chromaticNumber_le_of_hom {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) : G.chromaticNumber ≤ H.chromaticNumber := by
  by_cases hH : H.chromaticNumber = ⊤
  · simp [hH]
  · have hc : G.Colorable H.chromaticNumber.toNat :=
      (colorable_of_chromaticNumber_ne_top hH).of_hom f
    exact hc.chromaticNumber_le.trans_eq (ENat.natCast_toNat hH)

private lemma Iso.chromaticNumber_eq_aux {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (Iso.chromaticNumber_le_of_hom e.toHom) (Iso.chromaticNumber_le_of_hom e.symm.toHom)

/-- Graph isomorphisms preserve `villainy`. -/
theorem Iso.villainy_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : villainy G = villainy H := by
  classical
  have hchr : G.chromaticNumber.toNat = H.chromaticNumber.toNat :=
    congrArg ENat.toNat (Iso.chromaticNumber_eq_aux e)
  have hemp : IsEmpty V ↔ IsEmpty W := e.toEquiv.isEmpty_congr
  by_cases hV : IsEmpty V
  · have hW : IsEmpty W := hemp.mp hV
    simp [villainy, hV, hW]
  · have hW : ¬ IsEmpty W := fun h ↦ hV (hemp.mpr h)
    have : Nonempty V := not_isEmpty_iff.mp hV
    have : Nonempty W := not_isEmpty_iff.mp hW
    rw [villainy_eq_sup_of_chromaticNumber_toNat G hchr,
      villainy_eq_sup_of_chromaticNumber_toNat H rfl,
      Iso.feasibleProfilesOf_eq e H.chromaticNumber.toNat]
    refine Finset.sup_congr rfl fun p _ ↦ Iso.repairRadiusOf_eq e H.chromaticNumber.toNat p

/-- Graph isomorphisms preserve `weakVillainy`. -/
theorem Iso.weakVillainy_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : weakVillainy G = weakVillainy H := by
  classical
  have hchr : G.chromaticNumber.toNat = H.chromaticNumber.toNat :=
    congrArg ENat.toNat (Iso.chromaticNumber_eq_aux e)
  have hemp : IsEmpty V ↔ IsEmpty W := e.toEquiv.isEmpty_congr
  by_cases hV : IsEmpty V
  · have hW : IsEmpty W := hemp.mp hV
    simp [weakVillainy, hV, hW]
  · have hW : ¬ IsEmpty W := fun h ↦ hV (hemp.mpr h)
    have : Nonempty V := not_isEmpty_iff.mp hV
    have : Nonempty W := not_isEmpty_iff.mp hW
    rw [weakVillainy_eq_sup_of_chromaticNumber_toNat G hchr,
      weakVillainy_eq_sup_of_chromaticNumber_toNat H rfl,
      Iso.feasibleProfilesOf_eq e H.chromaticNumber.toNat]
    refine Finset.sup_congr rfl fun p _ ↦ Iso.paletteRadius_eq e H.chromaticNumber.toNat p

/-! ### Concrete sanity evaluations on $K_3$ and $K_{1,2}$ -/

/-- Any injective word `w : Fin n → Fin n` defines a proper coloring of `completeGraph (Fin n)`. -/
lemma completeGraph_coloring_of_injective {n : ℕ} {w : Fin n → Fin n}
    (hinj : Function.Injective w) :
    ∃ y : (completeGraph (Fin n)).Coloring (Fin n), (y : Fin n → Fin n) = w :=
  ⟨Coloring.mk w fun huv ↦ hinj.ne huv, rfl⟩

/-- Both ordinary and weak villainy of $K_3$ vanish: $B(K_3) = B_{\mathrm w}(K_3) = 0$. -/
theorem villainy_completeGraph_fin3 : villainy (completeGraph (Fin 3)) = 0 := by
  have hchr : (completeGraph (Fin 3)).chromaticNumber.toNat = 3 := by
    simp [chromaticNumber_top]
  rw [villainy_eq_sup_of_chromaticNumber_toNat _ hchr]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun p hp ↦ ?_
  change repairRadiusOf (completeGraph (Fin 3)) 3 p ≤ 0
  refine Finset.sup_le fun w hw ↦ ?_
  obtain ⟨y₀, hy₀⟩ := (mem_feasibleProfilesOf_iff _ 3 p).mp hp
  have hy₀_inj : Function.Injective y₀ := fun u v huv ↦ by
    by_contra hne
    exact y₀.valid hne huv
  have hy₀_bij : Function.Bijective y₀ :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hy₀_inj, rfl⟩
  have hsum : ∑ i : Fin 3, profile w i = 3 := by simp [sum_profile_eq_card]
  have heq1 : ∀ i : Fin 3, profile w i = 1 := by
    have hp_eq : profile w = profile y₀ := ((mem_wordClass_iff _ _ _ _).mp hw).trans hy₀.symm
    have hpos : ∀ i : Fin 3, 1 ≤ profile w i := by
      intro i
      obtain ⟨v, hv⟩ := hy₀_bij.2 i
      rw [hp_eq, profile_def]
      exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
    simp only [Fin.sum_univ_three] at hsum
    intro i; fin_cases i <;> dsimp <;> omega
  have hinj : Function.Injective w := by
    intro u v huv
    by_contra hne
    have hcard : 2 ≤ profile w (w u) := by
      rw [profile_def]
      refine Finset.one_lt_card.mpr ?_
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩, v, mem_filter.mpr ⟨mem_univ _, huv.symm⟩, hne⟩
    have := heq1 (w u)
    omega
  obtain ⟨y, hy⟩ := completeGraph_coloring_of_injective hinj
  have hy_mem : y ∈ properClassOf (completeGraph (Fin 3)) 3 p := by
    rw [mem_properClassOf_iff, hy]
    exact (mem_wordClass_iff _ _ _ _).mp hw
  have hle := minProperDistWithProfile_le w hy_mem
  rw [hy, hammingDist_self] at hle
  exact hle

/-- Weak villainy of $K_3$ vanishes: $B_{\mathrm w}(K_3) = 0$. -/
theorem weakVillainy_completeGraph_fin3 : weakVillainy (completeGraph (Fin 3)) = 0 :=
  Nat.eq_zero_of_le_zero ((weakVillainy_le_villainy _).trans villainy_completeGraph_fin3.le)

end ProfilesAndRadii
end Papers.arxiv_2610_13556
