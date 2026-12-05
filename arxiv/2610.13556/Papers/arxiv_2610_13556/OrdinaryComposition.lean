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

public import Papers.arxiv_2610_13556.Defs
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Response Functions, Disjoint-Union Composition, and Equality Criterion

Formalization of Section 4.3 ( through ) of
`chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`).

## Main declarations

- `Papers.arxiv_2610_13556.ResponseFn`, `Papers.arxiv_2610_13556.wordResponse`,
  `Papers.arxiv_2610_13556.maximalResponses`, `Papers.arxiv_2610_13556.responseFrontier`:
  repair response functions $f_w : (\mathrm{Fin}\, k \to \mathbb N) \to \mathbb N \cup \{\infty\}$,
  coordinatewise dominance pruning $\mathrm{Max}$, and response antichains
  $\mathcal R_k(J, \mathbf a)$.
- `Papers.arxiv_2610_13556.minPlusConv`, `Papers.arxiv_2610_13556.minPlusConvSet`,
  `Papers.arxiv_2610_13556.wordResponse_sumElim`: min-plus convolution $f \star g$ and additivity
  of response functions under disjoint union.
- `Papers.arxiv_2610_13556.responseFrontier_sum`,
  `Papers.arxiv_2610_13556.responseFrontier_sum_assoc`,
  `Papers.arxiv_2610_13556.responseFrontier_sum_comm`,
  `Papers.arxiv_2610_13556.villainy_eq_sup_responseFrontier`: associative and commutative
  composition of response frontiers under disjoint union and diagonal recovery of $B(G)$.
- `Papers.arxiv_2610_13556.villainy_completeBipartiteGraph_fin1_fin2`,
  `Papers.arxiv_2610_13556.repairRadiusOf_two_P3_three_three`,
  `Papers.arxiv_2610_13556.villainy_two_P3`: worked $P_3 = K_{1,2}$ and $2P_3$ example showing
  necessity of retaining the response antichain rather than coordinatewise maxima.
- `Papers.arxiv_2610_13556.sublevelSet`, `Papers.arxiv_2610_13556.budgetCover`,
  `Papers.arxiv_2610_13556.villainy_sum_le_iff`,
  `Papers.arxiv_2610_13556.villainy_sum_eq_add_iff`: sublevel sets $\mathcal L_f(j)$, budget
  covers $\mathcal K_L(f, g)$, and the exact characterization of $B(G \sqcup H) \le L$ and
  $B(G \sqcup H) = B(G) + B(H)$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - : `ResponseFn`, `wordResponse`, `maximalResponses`,
    `maximalResponses_antichain`, `exists_maximalResponse_ge`, `responseFrontier`, `minPlusConv`,
    `minPlusConvSet`, `minPlusConv_assoc`, `minPlusConv_comm`, `minPlusConv_mono`,
    `wordResponse_sumElim`.
  - : `responseFrontier_sum`, `responseFrontier_sum_assoc`,
    `responseFrontier_sum_comm`, `villainy_eq_sup_responseFrontier`.
  - Worked example on $P_3 = K_{1,2}$ and $2P_3$: `villainy_completeBipartiteGraph_fin1_fin2`,
    `repairRadiusOf_two_P3_three_three`, `villainy_two_P3`,
    `responseFrontier_P3_coordSup_conv_three_three`.
  - : `sublevelSet`, `budgetCover`, `villainy_sum_le_iff`,
    `villainy_sum_eq_add_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section ResponseFunctions

/-! ### Repair response functions and coordinatewise maximal antichains -/

/-- A repair response function on a $k$-color palette, assigning a cost in
`WithTop ℕ` (`ℕ ∪ {∞}`) to each target profile `Fin k → ℕ`. -/
abbrev ResponseFn (k : ℕ) := (Fin k → ℕ) → WithTop ℕ

lemma responseFn_le_iff {k : ℕ} {f g : ResponseFn k} : f ≤ g ↔ ∀ p, f p ≤ g p := Iff.rfl

/-- The response function $f_w$ of a word $w : V \to \mathrm{Fin}\, k$, equal to
`minProperDistWithProfile J k p w` on feasible profiles `p ∈ feasibleProfilesOf J k` and `⊤`
outside `feasibleProfilesOf J k`. -/
noncomputable def wordResponse {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) : ResponseFn k := by
  classical
  exact fun p ↦
    if p ∈ feasibleProfilesOf J k then (minProperDistWithProfile J k p w : WithTop ℕ) else ⊤

lemma wordResponse_def {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) (p : Fin k → ℕ) :
    wordResponse J k w p =
      if p ∈ feasibleProfilesOf J k then (minProperDistWithProfile J k p w : WithTop ℕ)
      else ⊤ := rfl

@[simp]
lemma wordResponse_of_mem {V : Type*} [Fintype V] {J : SimpleGraph V} {k : ℕ}
    {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf J k) (w : V → Fin k) :
    wordResponse J k w p = (minProperDistWithProfile J k p w : WithTop ℕ) := by
  classical
  simp [wordResponse_def, hp]

@[simp]
lemma wordResponse_of_notMem {V : Type*} [Fintype V] {J : SimpleGraph V} {k : ℕ}
    {p : Fin k → ℕ} (hp : p ∉ feasibleProfilesOf J k) (w : V → Fin k) :
    wordResponse J k w p = ⊤ := by
  classical
  simp [wordResponse_def, hp]

lemma wordResponse_ne_top_iff {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) (p : Fin k → ℕ) :
    wordResponse J k w p ≠ ⊤ ↔ p ∈ feasibleProfilesOf J k := by
  by_cases hp : p ∈ feasibleProfilesOf J k
  · simp [hp]
  · simp [hp]

lemma wordResponse_le_natCast_iff {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) (p : Fin k → ℕ) (n : ℕ) :
    wordResponse J k w p ≤ (n : WithTop ℕ) ↔
      ∃ y ∈ properClassOf J k p, hammingDist w y ≤ n := by
  by_cases hp : p ∈ feasibleProfilesOf J k
  · rw [wordResponse_of_mem hp, Nat.cast_le]
    constructor
    · intro hle
      obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp w
      exact ⟨y, hy, heq.trans_le hle⟩
    · rintro ⟨y, hy, hle⟩
      exact (minProperDistWithProfile_le w hy).trans hle
  · rw [wordResponse_of_notMem hp]
    simp only [top_le_iff, WithTop.natCast_ne_top, false_iff, not_exists, not_and]
    intro y hy _
    exact hp ((mem_feasibleProfilesOf_iff J k p).mpr ⟨y, (mem_properClassOf_iff J k p y).mp hy⟩)

/-- Retain the coordinatewise maximal functions in `S`, discarding strictly dominated ones. -/
noncomputable def maximalResponses {k : ℕ} (S : Finset (ResponseFn k)) :
    Finset (ResponseFn k) := by
  classical
  exact S.filter fun f ↦ ∀ g ∈ S, f ≤ g → f = g

@[simp]
lemma mem_maximalResponses_iff {k : ℕ} {S : Finset (ResponseFn k)} {f : ResponseFn k} :
    f ∈ maximalResponses S ↔ f ∈ S ∧ ∀ g ∈ S, f ≤ g → f = g := by
  classical
  simp [maximalResponses]

lemma maximalResponses_subset {k : ℕ} (S : Finset (ResponseFn k)) :
    maximalResponses S ⊆ S := by
  intro f hf
  exact (mem_maximalResponses_iff.mp hf).1

/-- Distinct elements of `maximalResponses S` are pairwise incomparable coordinatewise. -/
lemma maximalResponses_antichain {k : ℕ} (S : Finset (ResponseFn k)) :
    IsAntichain (· ≤ ·) (maximalResponses S : Set (ResponseFn k)) := by
  intro f hf g hg hne hle
  exact hne ((mem_maximalResponses_iff.mp hf).2 g (maximalResponses_subset S hg) hle)

/-- Every element of `S` is dominated coordinatewise by some element of `maximalResponses S`. -/
lemma exists_maximalResponse_ge {k : ℕ} {S : Finset (ResponseFn k)} {f : ResponseFn k}
    (hf : f ∈ S) : ∃ g ∈ maximalResponses S, f ≤ g := by
  classical
  suffices h : ∀ n : ℕ, ∀ f ∈ S, #(S.filter fun g ↦ f ≤ g) = n →
      ∃ g ∈ maximalResponses S, f ≤ g from h _ f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hcard
    by_cases hmax : ∀ g ∈ S, f ≤ g → f = g
    · exact ⟨f, mem_maximalResponses_iff.mpr ⟨hf, hmax⟩, le_rfl⟩
    · push Not at hmax
      obtain ⟨f', hf', hle', hne'⟩ := hmax
      have hss : S.filter (fun g ↦ f' ≤ g) ⊂ S.filter (fun g ↦ f ≤ g) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun g hg ↦ ?_, fun heq ↦ ?_⟩
        · rw [mem_filter] at hg ⊢
          exact ⟨hg.1, hle'.trans hg.2⟩
        · have hf_mem : f ∈ S.filter (fun g ↦ f ≤ g) := mem_filter.mpr ⟨hf, le_rfl⟩
          rw [← heq, mem_filter] at hf_mem
          exact hne' (le_antisymm hle' hf_mem.2)
      have hlt : #(S.filter fun g ↦ f' ≤ g) < n := hcard ▸ Finset.card_lt_card hss
      obtain ⟨g, hg, hfg⟩ := ih _ hlt f' hf' rfl
      exact ⟨g, hg, hle'.trans hfg⟩

/-- Pruning a superset `B` down to a dominating subset `A` leaves `maximalResponses` unchanged. -/
lemma maximalResponses_eq_of_subset_of_dominated {k : ℕ} {A B : Finset (ResponseFn k)}
    (hsub : A ⊆ B) (hdom : ∀ g ∈ B, ∃ f ∈ A, g ≤ f) :
    maximalResponses A = maximalResponses B := by
  classical
  ext h
  simp only [mem_maximalResponses_iff]
  constructor
  · rintro ⟨hhA, hmaxA⟩
    refine ⟨hsub hhA, fun g hgB hhg ↦ ?_⟩
    obtain ⟨f, hfA, hgf⟩ := hdom g hgB
    have hhf : h = f := hmaxA f hfA (hhg.trans hgf)
    exact le_antisymm hhg (hhf ▸ hgf)
  · rintro ⟨hhB, hmaxB⟩
    obtain ⟨f, hfA, hhf⟩ := hdom h hhB
    have heq : h = f := hmaxB f (hsub hfA) hhf
    exact ⟨heq ▸ hfA, fun g hgA hhg ↦ hmaxB g (hsub hgA) hhg⟩

/-- The response frontier $\mathcal R_k(J, \mathbf a) =
\mathrm{Max}\{f_w : \mathbf m(w) = \mathbf a\}$ of coordinatewise maximal repair response
functions on source profile `a`. -/
noncomputable def responseFrontier {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (a : Fin k → ℕ) : Finset (ResponseFn k) := by
  classical
  exact maximalResponses ((wordClass J k a).image (wordResponse J k))

lemma exists_word_of_mem_responseFrontier {V : Type*} [Fintype V] {J : SimpleGraph V} {k : ℕ}
    {a : Fin k → ℕ} {f : ResponseFn k} (hf : f ∈ responseFrontier J k a) :
    ∃ w ∈ wordClass J k a, wordResponse J k w = f := by
  classical
  exact Finset.mem_image.mp (maximalResponses_subset _ hf)

lemma exists_mem_responseFrontier_ge_wordResponse {V : Type*} [Fintype V] {J : SimpleGraph V}
    {k : ℕ} {a : Fin k → ℕ} {w : V → Fin k} (hw : w ∈ wordClass J k a) :
    ∃ f ∈ responseFrontier J k a, wordResponse J k w ≤ f := by
  classical
  exact exists_maximalResponse_ge (Finset.mem_image_of_mem (wordResponse J k) hw)

lemma responseFrontier_antichain {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (a : Fin k → ℕ) :
    IsAntichain (· ≤ ·) (responseFrontier J k a : Set (ResponseFn k)) :=
  maximalResponses_antichain _

/-! ### Min-plus convolution of response functions -/

/-- Min-plus convolution $(f \star g)(\mathbf p) = \inf_{\mathbf u + \mathbf v = \mathbf p}
(f(\mathbf u) + g(\mathbf v))$ on response functions. -/
noncomputable def minPlusConv {k : ℕ} (f g : ResponseFn k) : ResponseFn k := fun p ↦
  (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (p i)).inf fun u ↦ f u + g (p - u)

lemma minPlusConv_def {k : ℕ} (f g : ResponseFn k) (p : Fin k → ℕ) :
    minPlusConv f g p =
      (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (p i)).inf fun u ↦ f u + g (p - u) := rfl

lemma minPlusConv_le_iff {k : ℕ} (f g : ResponseFn k) (p : Fin k → ℕ) (c : WithTop ℕ) :
    minPlusConv f g p ≤ c ↔ ∃ u v : Fin k → ℕ, u + v = p ∧ f u + g v ≤ c := by
  let box := Fintype.piFinset fun i : Fin k ↦ Finset.Iic (p i)
  have hmem_box : ∀ u : Fin k → ℕ, u ∈ box ↔ u ≤ p := by
    intro u
    simp [box, Fintype.mem_piFinset, Pi.le_def]
  constructor
  · intro hle
    have hne : box.Nonempty := ⟨0, (hmem_box 0).mpr (Pi.le_def.mpr fun _ ↦ Nat.zero_le _)⟩
    have hinf' : box.inf' hne (fun u ↦ f u + g (p - u)) ≤ c := by
      rwa [Finset.inf'_eq_inf]
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hne (fun u ↦ f u + g (p - u))
    have hu_le : u ≤ p := (hmem_box u).mp hu
    have hadd : u + (p - u) = p := funext fun i ↦ Nat.add_sub_of_le (hu_le i)
    exact ⟨u, p - u, hadd, heq.symm.trans_le hinf'⟩
  · rintro ⟨u, v, rfl, hle⟩
    have hu_mem : u ∈ box := (hmem_box u).mpr (Pi.le_def.mpr fun i ↦ Nat.le_add_right (u i) (v i))
    have hv_eq : u + v - u = v := funext fun i ↦ Nat.add_sub_cancel_left (u i) (v i)
    calc minPlusConv f g (u + v)
        ≤ f u + g (u + v - u) := Finset.inf_le hu_mem
      _ = f u + g v := by rw [hv_eq]
      _ ≤ c := hle

lemma minPlusConv_apply_le {k : ℕ} (f g : ResponseFn k) {u v : Fin k → ℕ} :
    minPlusConv f g (u + v) ≤ f u + g v :=
  (minPlusConv_le_iff f g (u + v) _).mpr ⟨u, v, rfl, le_rfl⟩

/-- Min-plus convolution is commutative. -/
theorem minPlusConv_comm {k : ℕ} (f g : ResponseFn k) :
    minPlusConv f g = minPlusConv g f := by
  ext p
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv, hle⟩ := (minPlusConv_le_iff g f p _).mp le_rfl
    calc minPlusConv f g p
        ≤ f v + g u := by rw [← huv, add_comm]; exact minPlusConv_apply_le f g
      _ = g u + f v := add_comm _ _
      _ ≤ minPlusConv g f p := hle
  · obtain ⟨u, v, huv, hle⟩ := (minPlusConv_le_iff f g p _).mp le_rfl
    calc minPlusConv g f p
        ≤ g v + f u := by rw [← huv, add_comm]; exact minPlusConv_apply_le g f
      _ = f u + g v := add_comm _ _
      _ ≤ minPlusConv f g p := hle

/-- Min-plus convolution is associative. -/
theorem minPlusConv_assoc {k : ℕ} (f g h : ResponseFn k) :
    minPlusConv (minPlusConv f g) h = minPlusConv f (minPlusConv g h) := by
  ext p
  refine le_antisymm ?_ ?_
  · obtain ⟨u, vw, hp, hle⟩ := (minPlusConv_le_iff f (minPlusConv g h) p _).mp le_rfl
    obtain ⟨v, w, hvw, hle'⟩ := (minPlusConv_le_iff g h vw _).mp le_rfl
    calc minPlusConv (minPlusConv f g) h p
        ≤ minPlusConv f g (u + v) + h w := by
          rw [← hp, ← hvw, ← add_assoc]
          exact minPlusConv_apply_le _ _
      _ ≤ (f u + g v) + h w := add_le_add_left (minPlusConv_apply_le _ _) _
      _ = f u + (g v + h w) := add_assoc _ _ _
      _ ≤ f u + minPlusConv g h vw := add_le_add_right hle' _
      _ ≤ minPlusConv f (minPlusConv g h) p := hle
  · obtain ⟨uv, w, hp, hle⟩ := (minPlusConv_le_iff (minPlusConv f g) h p _).mp le_rfl
    obtain ⟨u, v, huv, hle'⟩ := (minPlusConv_le_iff f g uv _).mp le_rfl
    calc minPlusConv f (minPlusConv g h) p
        ≤ f u + minPlusConv g h (v + w) := by
          rw [← hp, ← huv, add_assoc]
          exact minPlusConv_apply_le _ _
      _ ≤ f u + (g v + h w) := add_le_add_right (minPlusConv_apply_le _ _) _
      _ = (f u + g v) + h w := (add_assoc _ _ _).symm
      _ ≤ minPlusConv f g uv + h w := add_le_add_left hle' _
      _ ≤ minPlusConv (minPlusConv f g) h p := hle

/-- Min-plus convolution is monotone in both arguments. -/
theorem minPlusConv_mono {k : ℕ} {f f' g g' : ResponseFn k} (hf : f ≤ f') (hg : g ≤ g') :
    minPlusConv f g ≤ minPlusConv f' g' := by
  intro p
  obtain ⟨u, v, huv, hle⟩ := (minPlusConv_le_iff f' g' p _).mp le_rfl
  calc minPlusConv f g p
      ≤ f u + g v := by rw [← huv]; exact minPlusConv_apply_le f g
    _ ≤ f' u + g' v := add_le_add (hf u) (hg v)
    _ ≤ minPlusConv f' g' p := hle

/-- Setwise min-plus convolution $\mathcal U \star \mathcal V = \{f \star g : f \in \mathcal U,
g \in \mathcal V\}$. -/
noncomputable def minPlusConvSet {k : ℕ} (U V : Finset (ResponseFn k)) :
    Finset (ResponseFn k) := by
  classical
  exact (U ×ˢ V).image fun fg ↦ minPlusConv fg.1 fg.2

@[simp]
lemma mem_minPlusConvSet_iff {k : ℕ} (U V : Finset (ResponseFn k)) (h : ResponseFn k) :
    h ∈ minPlusConvSet U V ↔ ∃ f ∈ U, ∃ g ∈ V, minPlusConv f g = h := by
  classical
  simp only [minPlusConvSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩; exact ⟨f, hf, g, hg, rfl⟩
  · rintro ⟨f, hf, g, hg, rfl⟩; exact ⟨f, g, ⟨hf, hg⟩, rfl⟩

/-! ### Disjoint-union decomposition of profiles, colorings, and word responses -/

lemma mem_feasibleProfilesOf_sum_iff {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (p : Fin k → ℕ) :
    p ∈ feasibleProfilesOf (G ⊕g H) k ↔
      ∃ u ∈ feasibleProfilesOf G k, ∃ v ∈ feasibleProfilesOf H k, u + v = p := by
  simp only [mem_feasibleProfilesOf_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨profile (c.sumLeft : V → Fin k), ⟨c.sumLeft, rfl⟩,
      profile (c.sumRight : W → Fin k), ⟨c.sumRight, rfl⟩, ?_⟩
    have hcoe : (c : V ⊕ W → Fin k) = Sum.elim c.sumLeft c.sumRight := by
      ext (v | w) <;> rfl
    rw [hcoe, profile_sumElim]
  · rintro ⟨u, ⟨cG, rfl⟩, v, ⟨cH, rfl⟩, rfl⟩
    refine ⟨cG.sum cH, ?_⟩
    exact profile_sumElim cG cH

/-- The response function of `Sum.elim w z` on `G ⊕g H` equals the min-plus convolution of the
response functions of `w` on `G` and `z` on `H`. -/
theorem wordResponse_sumElim {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (w : V → Fin k) (z : W → Fin k) :
    wordResponse (G ⊕g H) k (Sum.elim w z) =
      minPlusConv (wordResponse G k w) (wordResponse H k z) := by
  ext p
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv, hle⟩ :=
      (minPlusConv_le_iff (wordResponse G k w) (wordResponse H k z) p _).mp le_rfl
    refine le_trans ?_ hle
    by_cases hu : u ∈ feasibleProfilesOf G k
    · by_cases hv : v ∈ feasibleProfilesOf H k
      · have hp : p ∈ feasibleProfilesOf (G ⊕g H) k :=
          (mem_feasibleProfilesOf_sum_iff G H k p).mpr ⟨u, hu, v, hv, huv⟩
        rw [wordResponse_of_mem hp, wordResponse_of_mem hu, wordResponse_of_mem hv]
        obtain ⟨cG, hcG, hdG⟩ := exists_properClassOf_hammingDist_eq hu w
        obtain ⟨cH, hcH, hdH⟩ := exists_properClassOf_hammingDist_eq hv z
        have hc_mem : cG.sum cH ∈ properClassOf (G ⊕g H) k p := by
          rw [mem_properClassOf_iff, ← huv]
          exact (profile_sumElim cG cH).trans
            (congrArg₂ (· + ·) ((mem_properClassOf_iff G k u cG).mp hcG)
              ((mem_properClassOf_iff H k v cH).mp hcH))
        have hdist : hammingDist (Sum.elim w z) (cG.sum cH : V ⊕ W → Fin k) =
            hammingDist w cG + hammingDist z cH :=
          TauCeti.hammingDist_sumElim w cG z cH
        have hnat : minProperDistWithProfile (G ⊕g H) k p (Sum.elim w z) ≤
            minProperDistWithProfile G k u w + minProperDistWithProfile H k v z := by
          rw [← hdG, ← hdH, ← hdist]
          exact minProperDistWithProfile_le _ hc_mem
        exact_mod_cast hnat
      · simp [wordResponse_of_notMem hv]
    · simp [wordResponse_of_notMem hu]
  · by_cases hp : p ∈ feasibleProfilesOf (G ⊕g H) k
    · rw [wordResponse_of_mem hp]
      obtain ⟨c, hc, hdc⟩ := exists_properClassOf_hammingDist_eq hp (Sum.elim w z)
      let u : Fin k → ℕ := profile (c.sumLeft : V → Fin k)
      let v : Fin k → ℕ := profile (c.sumRight : W → Fin k)
      have hcoe : (c : V ⊕ W → Fin k) = Sum.elim c.sumLeft c.sumRight := by
        ext (x | y) <;> rfl
      have huv : u + v = p := by
        calc u + v
            = profile (Sum.elim (c.sumLeft : V → Fin k) c.sumRight) :=
              (profile_sumElim _ _).symm
          _ = profile (c : V ⊕ W → Fin k) := by rw [← hcoe]
          _ = p := (mem_properClassOf_iff (G ⊕g H) k p c).mp hc
      have hu : u ∈ feasibleProfilesOf G k :=
        (mem_feasibleProfilesOf_iff G k u).mpr ⟨c.sumLeft, rfl⟩
      have hv : v ∈ feasibleProfilesOf H k :=
        (mem_feasibleProfilesOf_iff H k v).mpr ⟨c.sumRight, rfl⟩
      have hcG : c.sumLeft ∈ properClassOf G k u := (mem_properClassOf_iff G k u _).mpr rfl
      have hcH : c.sumRight ∈ properClassOf H k v := (mem_properClassOf_iff H k v _).mpr rfl
      have hdist : hammingDist (Sum.elim w z) (c : V ⊕ W → Fin k) =
          hammingDist w c.sumLeft + hammingDist z c.sumRight := by
        rw [hcoe]
        exact TauCeti.hammingDist_sumElim w c.sumLeft z c.sumRight
      calc minPlusConv (wordResponse G k w) (wordResponse H k z) p
          ≤ wordResponse G k w u + wordResponse H k z v := by
            rw [← huv]; exact minPlusConv_apply_le _ _
        _ = ((minProperDistWithProfile G k u w + minProperDistWithProfile H k v z : ℕ) :
              WithTop ℕ) := by
            rw [wordResponse_of_mem hu, wordResponse_of_mem hv, Nat.cast_add]
        _ ≤ (minProperDistWithProfile (G ⊕g H) k p (Sum.elim w z) : WithTop ℕ) := by
            rw [← hdc, hdist]
            exact_mod_cast add_le_add (minProperDistWithProfile_le w hcG)
              (minProperDistWithProfile_le z hcH)
    · simp [wordResponse_of_notMem hp]

/-! ### Composition of response frontiers under disjoint union -/

/-- Unpruned union of min-plus convolutions of local response frontiers over splits
$\boldsymbol\alpha + \boldsymbol\beta = \mathbf a$. -/
noncomputable def convFrontierSplits {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (a : Fin k → ℕ) :
    Finset (ResponseFn k) := by
  classical
  exact ((allProfiles G k ×ˢ allProfiles H k).filter fun uv ↦ uv.1 + uv.2 = a).biUnion fun uv ↦
    minPlusConvSet (responseFrontier G k uv.1) (responseFrontier H k uv.2)

@[simp]
lemma mem_convFrontierSplits_iff {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (a : Fin k → ℕ) (h : ResponseFn k) :
    h ∈ convFrontierSplits G H k a ↔
      ∃ α ∈ allProfiles G k, ∃ β ∈ allProfiles H k, α + β = a ∧
        ∃ f ∈ responseFrontier G k α, ∃ g ∈ responseFrontier H k β, minPlusConv f g = h := by
  classical
  simp only [convFrontierSplits, mem_biUnion, mem_filter, mem_product, mem_minPlusConvSet_iff,
    Prod.exists]
  constructor
  · rintro ⟨α, β, ⟨⟨hα, hβ⟩, hαβ⟩, f, hf, g, hg, rfl⟩
    exact ⟨α, hα, β, hβ, hαβ, f, hf, g, hg, rfl⟩
  · rintro ⟨α, hα, β, hβ, hαβ, f, hf, g, hg, rfl⟩
    exact ⟨α, β, ⟨⟨hα, hβ⟩, hαβ⟩, f, hf, g, hg, rfl⟩

/-- Response frontier of a disjoint union `G ⊕g H` as maximal min-plus convolutions of local
response frontiers over splits `α + β = a`. -/
theorem responseFrontier_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (a : Fin k → ℕ) :
    responseFrontier (G ⊕g H) k a = maximalResponses (convFrontierSplits G H k a) := by
  classical
  let splits := (allProfiles G k ×ˢ allProfiles H k).filter fun uv ↦ uv.1 + uv.2 = a
  let raw : Finset (ResponseFn k) := splits.biUnion fun uv ↦
    minPlusConvSet ((wordClass G k uv.1).image (wordResponse G k))
      ((wordClass H k uv.2).image (wordResponse H k))
  have hraw_eq : (wordClass (G ⊕g H) k a).image (wordResponse (G ⊕g H) k) = raw := by
    ext h
    simp only [Finset.mem_image, mem_biUnion, mem_filter, mem_product, mem_minPlusConvSet_iff, raw,
      splits]
    constructor
    · rintro ⟨wGH, hwGH, rfl⟩
      let w : V → Fin k := fun v ↦ wGH (.inl v)
      let z : W → Fin k := fun y ↦ wGH (.inr y)
      have hwGH_eq : wGH = Sum.elim w z := by ext (v | y) <;> rfl
      have hprof : profile w + profile z = a := by
        rw [← profile_sumElim, ← hwGH_eq]
        exact (mem_wordClass_iff (G ⊕g H) k a wGH).mp hwGH
      refine ⟨(profile w, profile z),
        ⟨⟨(mem_allProfiles_iff_exists G k _).mpr ⟨w, rfl⟩,
          (mem_allProfiles_iff_exists H k _).mpr ⟨z, rfl⟩⟩, hprof⟩,
        wordResponse G k w, ⟨w, (mem_wordClass_iff G k _ w).mpr rfl, rfl⟩,
        wordResponse H k z, ⟨z, (mem_wordClass_iff H k _ z).mpr rfl, rfl⟩, ?_⟩
      rw [hwGH_eq, wordResponse_sumElim]
    · rintro ⟨⟨α, β⟩, ⟨⟨_, _⟩, hαβ⟩, _, ⟨w, hw, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨Sum.elim w z, ?_, wordResponse_sumElim G H k w z⟩
      rw [mem_wordClass_iff, profile_sumElim,
        (mem_wordClass_iff G k α w).mp hw, (mem_wordClass_iff H k β z).mp hz, hαβ]
  have hsub : convFrontierSplits G H k a ⊆ raw := by
    intro h hh
    obtain ⟨α, hα, β, hβ, hαβ, f, hf, g, hg, rfl⟩ :=
      (mem_convFrontierSplits_iff G H k a h).mp hh
    obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_responseFrontier hf
    obtain ⟨z, hz, rfl⟩ := exists_word_of_mem_responseFrontier hg
    simp only [mem_biUnion, mem_filter, mem_product, mem_minPlusConvSet_iff, mem_image, raw,
      splits]
    exact ⟨(α, β), ⟨⟨hα, hβ⟩, hαβ⟩, _, ⟨w, hw, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
  have hdom : ∀ h ∈ raw, ∃ h' ∈ convFrontierSplits G H k a, h ≤ h' := by
    intro h hh
    simp only [mem_biUnion, mem_filter, mem_product, mem_minPlusConvSet_iff, mem_image, raw,
      splits] at hh
    obtain ⟨⟨α, β⟩, ⟨⟨hα, hβ⟩, hαβ⟩, _, ⟨w, hw, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := hh
    obtain ⟨f, hf, hwf⟩ := exists_mem_responseFrontier_ge_wordResponse hw
    obtain ⟨g, hg, hzg⟩ := exists_mem_responseFrontier_ge_wordResponse hz
    refine ⟨minPlusConv f g, ?_, minPlusConv_mono hwf hzg⟩
    exact (mem_convFrontierSplits_iff G H k a _).mpr
      ⟨α, hα, β, hβ, hαβ, f, hf, g, hg, rfl⟩
  rw [responseFrontier, hraw_eq, maximalResponses_eq_of_subset_of_dominated hsub hdom]

lemma minPlusConvSet_comm {k : ℕ} (U V : Finset (ResponseFn k)) :
    minPlusConvSet U V = minPlusConvSet V U := by
  ext h
  simp only [mem_minPlusConvSet_iff]
  constructor
  · rintro ⟨f, hf, g, hg, rfl⟩
    exact ⟨g, hg, f, hf, minPlusConv_comm g f⟩
  · rintro ⟨g, hg, f, hf, rfl⟩
    exact ⟨f, hf, g, hg, minPlusConv_comm f g⟩

lemma minPlusConvSet_assoc {k : ℕ} (U V W : Finset (ResponseFn k)) :
    minPlusConvSet (minPlusConvSet U V) W = minPlusConvSet U (minPlusConvSet V W) := by
  ext h
  simp only [mem_minPlusConvSet_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, r, hr, rfl⟩
    exact ⟨f, hf, minPlusConv g r, ⟨g, hg, r, hr, rfl⟩, (minPlusConv_assoc f g r).symm⟩
  · rintro ⟨f, hf, _, ⟨g, hg, r, hr, rfl⟩, rfl⟩
    exact ⟨minPlusConv f g, ⟨f, hf, g, hg, rfl⟩, r, hr, minPlusConv_assoc f g r⟩

/-- Commutativity of pruned min-plus convolution on sets of response functions. -/
theorem maximalResponses_minPlusConvSet_comm {k : ℕ} (U V : Finset (ResponseFn k)) :
    maximalResponses (minPlusConvSet U V) = maximalResponses (minPlusConvSet V U) := by
  rw [minPlusConvSet_comm]

/-- Associativity of pruned min-plus convolution on sets of response functions. -/
theorem maximalResponses_minPlusConvSet_assoc {k : ℕ} (U V W : Finset (ResponseFn k)) :
    maximalResponses (minPlusConvSet (maximalResponses (minPlusConvSet U V)) W) =
      maximalResponses (minPlusConvSet U (maximalResponses (minPlusConvSet V W))) := by
  have hleft : maximalResponses (minPlusConvSet (maximalResponses (minPlusConvSet U V)) W) =
      maximalResponses (minPlusConvSet (minPlusConvSet U V) W) := by
    refine maximalResponses_eq_of_subset_of_dominated ?_ ?_
    · intro h hh
      obtain ⟨fg, hfg, r, hr, rfl⟩ := (mem_minPlusConvSet_iff _ _ _).mp hh
      exact (mem_minPlusConvSet_iff _ _ _).mpr ⟨fg, maximalResponses_subset _ hfg, r, hr, rfl⟩
    · intro h hh
      obtain ⟨fg, hfg, r, hr, rfl⟩ := (mem_minPlusConvSet_iff _ _ _).mp hh
      obtain ⟨fg', hfg', hle⟩ := exists_maximalResponse_ge hfg
      refine ⟨minPlusConv fg' r, ?_, minPlusConv_mono hle le_rfl⟩
      exact (mem_minPlusConvSet_iff _ _ _).mpr ⟨fg', hfg', r, hr, rfl⟩
  have hright : maximalResponses (minPlusConvSet U (maximalResponses (minPlusConvSet V W))) =
      maximalResponses (minPlusConvSet U (minPlusConvSet V W)) := by
    refine maximalResponses_eq_of_subset_of_dominated ?_ ?_
    · intro h hh
      obtain ⟨f, hf, gr, hgr, rfl⟩ := (mem_minPlusConvSet_iff _ _ _).mp hh
      exact (mem_minPlusConvSet_iff _ _ _).mpr ⟨f, hf, gr, maximalResponses_subset _ hgr, rfl⟩
    · intro h hh
      obtain ⟨f, hf, gr, hgr, rfl⟩ := (mem_minPlusConvSet_iff _ _ _).mp hh
      obtain ⟨gr', hgr', hle⟩ := exists_maximalResponse_ge hgr
      refine ⟨minPlusConv f gr', ?_, minPlusConv_mono le_rfl hle⟩
      exact (mem_minPlusConvSet_iff _ _ _).mpr ⟨f, hf, gr', hgr', rfl⟩
  rw [hleft, hright, minPlusConvSet_assoc]

/-- Graph isomorphisms preserve `responseFrontier`. -/
lemma Iso.responseFrontier_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (a : Fin k → ℕ) :
    responseFrontier G k a = responseFrontier H k a := by
  classical
  have hresp : ∀ w : W → Fin k, wordResponse G k (w ∘ e) = wordResponse H k w := by
    intro w
    ext p
    by_cases hp : p ∈ feasibleProfilesOf H k
    · have hpG : p ∈ feasibleProfilesOf G k := (Iso.feasibleProfilesOf_eq e k).symm ▸ hp
      rw [wordResponse_of_mem hpG, wordResponse_of_mem hp]
      congr 1
      apply le_antisymm
      · obtain ⟨yH, hyH, hEq⟩ := exists_properClassOf_hammingDist_eq hp w
        let yG : G.Coloring (Fin k) := yH.comp e.toHom
        have hyG : yG ∈ properClassOf G k p := by
          rw [mem_properClassOf_iff]
          exact (profile_comp_equiv e.toEquiv yH).trans ((mem_properClassOf_iff H k p yH).mp hyH)
        calc minProperDistWithProfile G k p (w ∘ e)
            ≤ hammingDist (w ∘ e) yG := minProperDistWithProfile_le _ hyG
          _ = hammingDist w yH := Equiv.hammingDist_comp e.toEquiv w yH
          _ = minProperDistWithProfile H k p w := hEq
      · obtain ⟨yG, hyG, hEq⟩ := exists_properClassOf_hammingDist_eq hpG (w ∘ e)
        let yH : H.Coloring (Fin k) := yG.comp e.symm.toHom
        have hyH : yH ∈ properClassOf H k p := by
          rw [mem_properClassOf_iff]
          exact (profile_comp_equiv e.symm.toEquiv yG).trans
            ((mem_properClassOf_iff G k p yG).mp hyG)
        calc minProperDistWithProfile H k p w
            ≤ hammingDist w yH := minProperDistWithProfile_le _ hyH
          _ = hammingDist (w ∘ e) yG := by
              have h := Equiv.hammingDist_comp e.toEquiv w yH
              have heq : (yH : W → Fin k) ∘ e.toEquiv = yG := by ext v; simp [yH]
              rw [heq] at h; exact h.symm
          _ = minProperDistWithProfile G k p (w ∘ e) := hEq
    · have hpG : p ∉ feasibleProfilesOf G k := by rwa [Iso.feasibleProfilesOf_eq e k]
      rw [wordResponse_of_notMem hpG, wordResponse_of_notMem hp]
  have himg : (wordClass G k a).image (wordResponse G k) =
      (wordClass H k a).image (wordResponse H k) := by
    ext f
    simp only [mem_image, mem_wordClass_iff]
    constructor
    · rintro ⟨wG, hwG, rfl⟩
      refine ⟨wG ∘ e.symm, ?_, ?_⟩
      · exact (profile_comp_equiv e.symm.toEquiv wG).trans hwG
      · have hcomp : (wG ∘ e.symm) ∘ e = wG := by ext v; simp
        rw [← hresp (wG ∘ e.symm), hcomp]
    · rintro ⟨wH, hwH, rfl⟩
      exact ⟨wH ∘ e, (profile_comp_equiv e.toEquiv wH).trans hwH, hresp wH⟩
  rw [responseFrontier, responseFrontier, himg]

/-- Disjoint-union response composition is commutative. -/
theorem responseFrontier_sum_comm {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (a : Fin k → ℕ) :
    responseFrontier (G ⊕g H) k a = responseFrontier (H ⊕g G) k a :=
  Iso.responseFrontier_eq SimpleGraph.Iso.sumComm k a

/-- Disjoint-union response composition is associative. -/
theorem responseFrontier_sum_assoc {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph V) (I : SimpleGraph W) (k : ℕ) (a : Fin k → ℕ) :
    responseFrontier ((G ⊕g H) ⊕g I) k a = responseFrontier (G ⊕g (H ⊕g I)) k a :=
  Iso.responseFrontier_eq SimpleGraph.Iso.sumAssoc k a

/-! ### Diagonal recovery of ordinary chromatic villainy -/

private lemma natCast_finset_sup {α : Type*} (s : Finset α) (φ : α → ℕ) :
    ((s.sup φ : ℕ) : WithTop ℕ) = s.sup fun x ↦ (φ x : WithTop ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sup_insert, ← ih]
    exact WithTop.coe_max (φ a) (t.sup φ)

/-- Diagonal recovery of ordinary villainy from the response frontiers on $\chi(G)$ colors:
$B(G) = \max_{\mathbf a \in \mathcal M_k(G)} \max_{f \in \mathcal R_k(G, \mathbf a)}
f(\mathbf a)$. -/
theorem villainy_eq_sup_responseFrontier {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : G.chromaticNumber.toNat = k) :
    (villainy G : WithTop ℕ) =
      (feasibleProfilesOf G k).sup fun a ↦ (responseFrontier G k a).sup fun f ↦ f a := by
  rw [villainy_eq_sup_of_chromaticNumber_toNat G hk, natCast_finset_sup]
  refine Finset.sup_congr rfl fun a ha ↦ ?_
  refine le_antisymm ?_ ?_
  · have hcast : (repairRadiusOf G k a : WithTop ℕ) =
        (wordClass G k a).sup fun w ↦ (minProperDistWithProfile G k a w : WithTop ℕ) :=
      natCast_finset_sup (wordClass G k a) (minProperDistWithProfile G k a)
    rw [hcast]
    refine Finset.sup_le fun w hw ↦ ?_
    obtain ⟨f, hf, hwf⟩ := exists_mem_responseFrontier_ge_wordResponse hw
    rw [← wordResponse_of_mem ha]
    exact (hwf a).trans (Finset.le_sup (f := fun f : ResponseFn k ↦ f a) hf)
  · refine Finset.sup_le fun f hf ↦ ?_
    obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_responseFrontier hf
    have hw_prof : profile w = a := (mem_wordClass_iff G k a w).mp hw
    rw [wordResponse_of_mem ha]
    exact Nat.cast_le.mpr (hw_prof ▸ minProperDistWithProfile_le_repairRadiusOf)

/-! ### Worked example on $P_3 = K_{1,2}$ and $2P_3$ -/

private abbrev p3Graph : SimpleGraph (Fin 1 ⊕ Fin 2) :=
  completeBipartiteGraph (Fin 1) (Fin 2)

private lemma p3Graph_chromaticNumber_toNat : p3Graph.chromaticNumber.toNat = 2 := by
  have hchr : p3Graph.chromaticNumber = 2 := by
    rw [SimpleGraph.chromaticNumber_eq_two_iff]
    refine ⟨SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 1) (Fin 2), ?_⟩
    intro hbot
    have hadj : p3Graph.Adj (.inl 0) (.inr 0) := by simp [p3Graph]
    rw [hbot] at hadj
    simp at hadj
  simp [hchr]

private def p3Coloring0 : p3Graph.Coloring (Fin 2) :=
  Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
    (by rintro (u | u) (v | v) hadj <;> simp_all [p3Graph])

private def p3Coloring1 : p3Graph.Coloring (Fin 2) :=
  Coloring.mk (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    (by rintro (u | u) (v | v) hadj <;> simp_all [p3Graph])

@[simp]
private lemma p3Coloring0_apply (v : Fin 1 ⊕ Fin 2) :
    (p3Coloring0 : Fin 1 ⊕ Fin 2 → Fin 2) v = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) v := rfl

@[simp]
private lemma p3Coloring1_apply (v : Fin 1 ⊕ Fin 2) :
    (p3Coloring1 : Fin 1 ⊕ Fin 2 → Fin 2) v = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) v := rfl

private lemma p3_profile_formula (w : Fin 1 ⊕ Fin 2 → Fin 2) (c : Fin 2) :
    profile w c =
      (if w (.inl 0) = c then 1 else 0) +
      (if w (.inr 0) = c then 1 else 0) +
      (if w (.inr 1) = c then 1 else 0) := by
  simp only [profile_def, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_two]
  split_ifs <;> omega

private lemma p3_hammingDist_formula (w : Fin 1 ⊕ Fin 2 → Fin 2) (y : p3Graph.Coloring (Fin 2)) :
    hammingDist w y =
      (if w (.inl 0) = y (.inl 0) then 0 else 1) +
      (if w (.inr 0) = y (.inr 0) then 0 else 1) +
      (if w (.inr 1) = y (.inr 1) then 0 else 1) := by
  simp only [hammingDist, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_two]
  split_ifs <;> omega

private lemma profile_p3Coloring0 : profile (p3Coloring0 : Fin 1 ⊕ Fin 2 → Fin 2) = ![1, 2] := by
  ext i
  fin_cases i <;> (rw [p3_profile_formula]; simp)

private lemma profile_p3Coloring1 : profile (p3Coloring1 : Fin 1 ⊕ Fin 2 → Fin 2) = ![2, 1] := by
  ext i
  fin_cases i <;> (rw [p3_profile_formula]; simp)

private lemma p3Coloring_eq_zero_or_one (y : p3Graph.Coloring (Fin 2)) :
    y = p3Coloring0 ∨ y = p3Coloring1 := by
  have h0 : y (.inl 0) ≠ y (.inr 0) := y.valid (by simp [p3Graph])
  have h1 : y (.inl 0) ≠ y (.inr 1) := y.valid (by simp [p3Graph])
  rcases Fin.exists_fin_two.mp ⟨y (.inl 0), rfl⟩ with hc | hc
  · left
    ext (u | v)
    · fin_cases u; simp [hc]
    · fin_cases v
      · rcases Fin.exists_fin_two.mp ⟨y (.inr 0), rfl⟩ with h0' | h0' <;> simp_all
      · rcases Fin.exists_fin_two.mp ⟨y (.inr 1), rfl⟩ with h1' | h1' <;> simp_all
  · right
    ext (u | v)
    · fin_cases u; simp [hc]
    · fin_cases v
      · rcases Fin.exists_fin_two.mp ⟨y (.inr 0), rfl⟩ with h0' | h0' <;> simp_all
      · rcases Fin.exists_fin_two.mp ⟨y (.inr 1), rfl⟩ with h1' | h1' <;> simp_all

private lemma mem_feasibleProfilesOf_p3Graph_iff (p : Fin 2 → ℕ) :
    p ∈ feasibleProfilesOf p3Graph 2 ↔ p = ![1, 2] ∨ p = ![2, 1] := by
  rw [mem_feasibleProfilesOf_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rcases p3Coloring_eq_zero_or_one y with rfl | rfl
    · exact Or.inl profile_p3Coloring0
    · exact Or.inr profile_p3Coloring1
  · rintro (rfl | rfl)
    · exact ⟨p3Coloring0, profile_p3Coloring0⟩
    · exact ⟨p3Coloring1, profile_p3Coloring1⟩

private lemma p3_hammingDist_y0_le_profile (w : Fin 1 ⊕ Fin 2 → Fin 2) :
    hammingDist w p3Coloring0 ≤ profile w 0 + 1 := by
  rw [p3_hammingDist_formula, p3_profile_formula]
  simp only [p3Coloring0_apply, Sum.elim_inl, Sum.elim_inr]
  rcases Fin.exists_fin_two.mp ⟨w (.inl 0), rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 0), rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 1), rfl⟩ with h2 | h2 <;>
    (simp only [h0, h1, h2]; decide)

private lemma p3_hammingDist_y1_le_profile (w : Fin 1 ⊕ Fin 2 → Fin 2) :
    hammingDist w p3Coloring1 ≤ profile w 1 + 1 := by
  rw [p3_hammingDist_formula, p3_profile_formula]
  simp only [p3Coloring1_apply, Sum.elim_inl, Sum.elim_inr]
  rcases Fin.exists_fin_two.mp ⟨w (.inl 0), rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 0), rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 1), rfl⟩ with h2 | h2 <;>
    (simp only [h0, h1, h2]; decide)

private lemma p3_hammingDist_y0_add_y1 (w : Fin 1 ⊕ Fin 2 → Fin 2) :
    hammingDist w p3Coloring0 + hammingDist w p3Coloring1 = 3 := by
  rw [p3_hammingDist_formula, p3_hammingDist_formula]
  simp only [p3Coloring0_apply, p3Coloring1_apply, Sum.elim_inl, Sum.elim_inr]
  rcases Fin.exists_fin_two.mp ⟨w (.inl 0), rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 0), rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 1), rfl⟩ with h2 | h2 <;>
    (simp only [h0, h1, h2]; decide)

private lemma p3_hammingDist_y0_parity (w : Fin 1 ⊕ Fin 2 → Fin 2) :
    hammingDist w p3Coloring0 % 2 = (profile w 0 + 1) % 2 := by
  rw [p3_hammingDist_formula, p3_profile_formula]
  simp only [p3Coloring0_apply, Sum.elim_inl, Sum.elim_inr]
  rcases Fin.exists_fin_two.mp ⟨w (.inl 0), rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 0), rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨w (.inr 1), rfl⟩ with h2 | h2 <;>
    (simp only [h0, h1, h2]; decide)

/-- Ordinary chromatic villainy of $P_3 = K_{1,2}$ equals $2$. -/
theorem villainy_completeBipartiteGraph_fin1_fin2 :
    villainy (completeBipartiteGraph (Fin 1) (Fin 2)) = 2 := by
  rw [villainy_eq_sup_of_chromaticNumber_toNat _ p3Graph_chromaticNumber_toNat]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp ↦ ?_
    change repairRadiusOf p3Graph 2 p ≤ 2
    refine Finset.sup_le fun w hw ↦ ?_
    rcases (mem_feasibleProfilesOf_p3Graph_iff p).mp hp with rfl | rfl
    · have hy0 : p3Coloring0 ∈ properClassOf p3Graph 2 ![1, 2] :=
        (mem_properClassOf_iff p3Graph 2 _ _).mpr profile_p3Coloring0
      have h0 : profile w 0 = 1 := by
        simpa using congrFun ((mem_wordClass_iff p3Graph 2 _ w).mp hw) 0
      have hle := p3_hammingDist_y0_le_profile w
      exact (minProperDistWithProfile_le w hy0).trans (by omega)
    · have hy1 : p3Coloring1 ∈ properClassOf p3Graph 2 ![2, 1] :=
        (mem_properClassOf_iff p3Graph 2 _ _).mpr profile_p3Coloring1
      have h1 : profile w 1 = 1 := by
        simpa using congrFun ((mem_wordClass_iff p3Graph 2 _ w).mp hw) 1
      have hle := p3_hammingDist_y1_le_profile w
      exact (minProperDistWithProfile_le w hy1).trans (by omega)
  · let w₁ : Fin 1 ⊕ Fin 2 → Fin 2 := Sum.elim (fun _ ↦ 1) (fun j ↦ j)
    have hw₁_prof : profile w₁ = ![1, 2] := by
      ext i
      fin_cases i <;> (rw [p3_profile_formula]; simp [w₁])
    have hp₁ : (![1, 2] : Fin 2 → ℕ) ∈ feasibleProfilesOf p3Graph 2 :=
      (mem_feasibleProfilesOf_p3Graph_iff _).mpr (Or.inl rfl)
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp₁ w₁
    have hy0 : y = p3Coloring0 := by
      rcases p3Coloring_eq_zero_or_one y with rfl | rfl
      · rfl
      · exfalso
        have hprof := ((mem_properClassOf_iff p3Graph 2 _ _).mp hy).symm.trans profile_p3Coloring1
        have h0 := congrFun hprof 0
        simp at h0
    have hd : hammingDist w₁ p3Coloring0 = 2 := by
      rw [p3_hammingDist_formula]
      simp [w₁]
    have hmin : minProperDistWithProfile p3Graph 2 ![1, 2] w₁ = 2 := by
      rw [← heq, hy0, hd]
    calc 2 = minProperDistWithProfile p3Graph 2 ![1, 2] w₁ := hmin.symm
      _ ≤ repairRadiusOf p3Graph 2 ![1, 2] := hw₁_prof ▸ minProperDistWithProfile_le_repairRadiusOf
      _ ≤ (feasibleProfilesOf p3Graph 2).sup (repairRadiusOf p3Graph 2) := Finset.le_sup hp₁

/-- On $2P_3$, the ordinary repair radius of the balanced profile $(3, 3)$ equals $2$, whereas
taking coordinatewise maxima of local frontiers first would give $\min\{2 + 2, 3 + 3\} = 4$. -/
theorem repairRadiusOf_two_P3_three_three :
    repairRadiusOf
      (completeBipartiteGraph (Fin 1) (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin 2))
      2 ![3, 3] = 2 := by
  let P₃ := p3Graph
  let c01 : (P₃ ⊕g P₃).Coloring (Fin 2) := p3Coloring0.sum p3Coloring1
  let c10 : (P₃ ⊕g P₃).Coloring (Fin 2) := p3Coloring1.sum p3Coloring0
  have hc01_prof : profile (c01 : (Fin 1 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 2) → Fin 2) = ![3, 3] := by
    rw [show (c01 : _ → Fin 2) = Sum.elim p3Coloring0 p3Coloring1 from rfl,
      profile_sumElim, profile_p3Coloring0, profile_p3Coloring1]
    ext i; fin_cases i <;> simp
  have hc10_prof : profile (c10 : (Fin 1 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 2) → Fin 2) = ![3, 3] := by
    rw [show (c10 : _ → Fin 2) = Sum.elim p3Coloring1 p3Coloring0 from rfl,
      profile_sumElim, profile_p3Coloring1, profile_p3Coloring0]
    ext i; fin_cases i <;> simp
  have hc01_mem : c01 ∈ properClassOf (P₃ ⊕g P₃) 2 ![3, 3] :=
    (mem_properClassOf_iff (P₃ ⊕g P₃) 2 _ _).mpr hc01_prof
  have hc10_mem : c10 ∈ properClassOf (P₃ ⊕g P₃) 2 ![3, 3] :=
    (mem_properClassOf_iff (P₃ ⊕g P₃) 2 _ _).mpr hc10_prof
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun wGH hwGH ↦ ?_
    let w : Fin 1 ⊕ Fin 2 → Fin 2 := fun v ↦ wGH (.inl v)
    let z : Fin 1 ⊕ Fin 2 → Fin 2 := fun v ↦ wGH (.inr v)
    have hwGH_eq : wGH = Sum.elim w z := by ext (v | v) <;> rfl
    have hsum3 : profile w 0 + profile z 0 = 3 := by
      have h := congrFun ((mem_wordClass_iff (P₃ ⊕g P₃) 2 _ wGH).mp hwGH) 0
      rw [hwGH_eq, profile_sumElim, Pi.add_apply] at h
      simpa using h
    have hd01 : hammingDist wGH c01 = hammingDist w p3Coloring0 + hammingDist z p3Coloring1 := by
      rw [hwGH_eq]; exact TauCeti.hammingDist_sumElim w p3Coloring0 z p3Coloring1
    have hd10 : hammingDist wGH c10 = hammingDist w p3Coloring1 + hammingDist z p3Coloring0 := by
      rw [hwGH_eq]; exact TauCeti.hammingDist_sumElim w p3Coloring1 z p3Coloring0
    have hsum6 : hammingDist wGH c01 + hammingDist wGH c10 = 6 := by
      rw [hd01, hd10]
      have h1 := p3_hammingDist_y0_add_y1 w
      have h2 := p3_hammingDist_y0_add_y1 z
      omega
    have heven : hammingDist wGH c01 % 2 = 0 := by
      rw [hd01]
      have h1 := p3_hammingDist_y0_parity w
      have h2 := p3_hammingDist_y0_parity z
      have h3 := p3_hammingDist_y0_add_y1 z
      omega
    have hmin_le : min (hammingDist wGH c01) (hammingDist wGH c10) ≤ 2 := by omega
    rcases le_total (hammingDist wGH c01) (hammingDist wGH c10) with hle | hle
    · exact (minProperDistWithProfile_le wGH hc01_mem).trans (by omega)
    · exact (minProperDistWithProfile_le wGH hc10_mem).trans (by omega)
  · let w₀ : (Fin 1 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 2) → Fin 2 :=
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    have hw₀_prof : profile w₀ = ![3, 3] := by
      rw [profile_sumElim]
      have hp0 : profile (fun _ : Fin 1 ⊕ Fin 2 ↦ (0 : Fin 2)) = ![3, 0] := by
        ext i; fin_cases i <;> (rw [p3_profile_formula]; simp)
      have hp1 : profile (fun _ : Fin 1 ⊕ Fin 2 ↦ (1 : Fin 2)) = ![0, 3] := by
        ext i; fin_cases i <;> (rw [p3_profile_formula]; simp)
      rw [hp0, hp1]
      ext i; fin_cases i <;> simp
    have hp33 : (![3, 3] : Fin 2 → ℕ) ∈ feasibleProfilesOf (P₃ ⊕g P₃) 2 :=
      (mem_feasibleProfilesOf_iff (P₃ ⊕g P₃) 2 _).mpr ⟨c01, hc01_prof⟩
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp33 w₀
    have hy_cases : y = c01 ∨ y = c10 := by
      have hy_prof := (mem_properClassOf_iff (P₃ ⊕g P₃) 2 _ y).mp hy
      rcases p3Coloring_eq_zero_or_one y.sumLeft with hL | hL <;>
        rcases p3Coloring_eq_zero_or_one y.sumRight with hR | hR
      · exfalso
        have hcoe : (y : _ → Fin 2) = Sum.elim p3Coloring0 p3Coloring0 := by
          funext x
          cases x with
          | inl v => exact congrFun (congrArg DFunLike.coe hL) v
          | inr v => exact congrFun (congrArg DFunLike.coe hR) v
        rw [hcoe, profile_sumElim, profile_p3Coloring0] at hy_prof
        have h0 := congrFun hy_prof 0
        simp at h0
      · left
        refine DFunLike.ext y c01 fun x ↦ ?_
        cases x with
        | inl v => exact congrFun (congrArg DFunLike.coe hL) v
        | inr v => exact congrFun (congrArg DFunLike.coe hR) v
      · right
        refine DFunLike.ext y c10 fun x ↦ ?_
        cases x with
        | inl v => exact congrFun (congrArg DFunLike.coe hL) v
        | inr v => exact congrFun (congrArg DFunLike.coe hR) v
      · exfalso
        have hcoe : (y : _ → Fin 2) = Sum.elim p3Coloring1 p3Coloring1 := by
          funext x
          cases x with
          | inl v => exact congrFun (congrArg DFunLike.coe hL) v
          | inr v => exact congrFun (congrArg DFunLike.coe hR) v
        rw [hcoe, profile_sumElim, profile_p3Coloring1] at hy_prof
        have h0 := congrFun hy_prof 0
        simp at h0
    have hd01 : hammingDist w₀ c01 = 4 := by
      rw [show (c01 : _ → Fin 2) = Sum.elim p3Coloring0 p3Coloring1 from rfl,
        TauCeti.hammingDist_sumElim, p3_hammingDist_formula, p3_hammingDist_formula]
      simp
    have hd10 : hammingDist w₀ c10 = 2 := by
      rw [show (c10 : _ → Fin 2) = Sum.elim p3Coloring1 p3Coloring0 from rfl,
        TauCeti.hammingDist_sumElim, p3_hammingDist_formula, p3_hammingDist_formula]
      simp
    have hmin : minProperDistWithProfile (P₃ ⊕g P₃) 2 ![3, 3] w₀ = 2 := by
      rcases hy_cases with hy_eq | hy_eq
      · rw [hy_eq, hd01] at heq
        have hle := (minProperDistWithProfile_le w₀ hc10_mem).trans_eq hd10
        omega
      · rw [hy_eq, hd10] at heq
        exact heq.symm
    calc 2 = minProperDistWithProfile (P₃ ⊕g P₃) 2 ![3, 3] w₀ := hmin.symm
      _ ≤ repairRadiusOf (P₃ ⊕g P₃) 2 ![3, 3] :=
        hw₀_prof ▸ minProperDistWithProfile_le_repairRadiusOf

/-- Taking coordinatewise maxima of the response frontiers of $P_3$ on profiles $(1, 2)$ and
$(2, 1)$ before min-plus convolution yields value $4$ at total profile $(3, 3)$, strictly larger
than the true radius $2$. -/
theorem responseFrontier_P3_coordSup_conv_three_three :
    minPlusConv ((responseFrontier (completeBipartiteGraph (Fin 1) (Fin 2)) 2 ![1, 2]).sup id)
      ((responseFrontier (completeBipartiteGraph (Fin 1) (Fin 2)) 2 ![2, 1]).sup id) ![3, 3] =
        (4 : WithTop ℕ) := by
  let P₃ := p3Graph
  let wCenter0 : Fin 1 ⊕ Fin 2 → Fin 2 := p3Coloring0
  let wLeaf0 : Fin 1 ⊕ Fin 2 → Fin 2 := Sum.elim (fun _ ↦ 1) (fun j ↦ j)
  let wCenter1 : Fin 1 ⊕ Fin 2 → Fin 2 := p3Coloring1
  let wLeaf1 : Fin 1 ⊕ Fin 2 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun j ↦ 1 - j)
  have hp12 : (![1, 2] : Fin 2 → ℕ) ∈ feasibleProfilesOf P₃ 2 :=
    (mem_feasibleProfilesOf_p3Graph_iff _).mpr (Or.inl rfl)
  have hp21 : (![2, 1] : Fin 2 → ℕ) ∈ feasibleProfilesOf P₃ 2 :=
    (mem_feasibleProfilesOf_p3Graph_iff _).mpr (Or.inr rfl)
  have hwC0 : wCenter0 ∈ wordClass P₃ 2 ![1, 2] :=
    (mem_wordClass_iff P₃ 2 _ _).mpr profile_p3Coloring0
  have hwL0 : wLeaf0 ∈ wordClass P₃ 2 ![1, 2] := by
    rw [mem_wordClass_iff]; ext i; fin_cases i <;> (rw [p3_profile_formula]; simp [wLeaf0])
  have hwC1 : wCenter1 ∈ wordClass P₃ 2 ![2, 1] :=
    (mem_wordClass_iff P₃ 2 _ _).mpr profile_p3Coloring1
  have hwL1 : wLeaf1 ∈ wordClass P₃ 2 ![2, 1] := by
    rw [mem_wordClass_iff]; ext i; fin_cases i <;> (rw [p3_profile_formula]; simp [wLeaf1])
  have hd_wC0_y1 : minProperDistWithProfile P₃ 2 ![2, 1] wCenter0 = 3 := by
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp21 wCenter0
    have hy1 : y = p3Coloring1 := by
      rcases p3Coloring_eq_zero_or_one y with rfl | rfl
      · exfalso; have h := congrFun (((mem_properClassOf_iff P₃ 2 _ _).mp hy).symm.trans
          profile_p3Coloring0) 0; simp at h
      · rfl
    rw [← heq, hy1, p3_hammingDist_formula]
    simp [wCenter0]
  have hd_wL0_y0 : minProperDistWithProfile P₃ 2 ![1, 2] wLeaf0 = 2 := by
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp12 wLeaf0
    have hy0 : y = p3Coloring0 := by
      rcases p3Coloring_eq_zero_or_one y with rfl | rfl
      · rfl
      · exfalso; have h := congrFun (((mem_properClassOf_iff P₃ 2 _ _).mp hy).symm.trans
          profile_p3Coloring1) 0; simp at h
    rw [← heq, hy0, p3_hammingDist_formula]
    simp [wLeaf0]
  have hd_wC1_y0 : minProperDistWithProfile P₃ 2 ![1, 2] wCenter1 = 3 := by
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp12 wCenter1
    have hy0 : y = p3Coloring0 := by
      rcases p3Coloring_eq_zero_or_one y with rfl | rfl
      · rfl
      · exfalso; have h := congrFun (((mem_properClassOf_iff P₃ 2 _ _).mp hy).symm.trans
          profile_p3Coloring1) 0; simp at h
    rw [← heq, hy0, p3_hammingDist_formula]
    simp [wCenter1]
  have hd_wL1_y1 : minProperDistWithProfile P₃ 2 ![2, 1] wLeaf1 = 2 := by
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp21 wLeaf1
    have hy1 : y = p3Coloring1 := by
      rcases p3Coloring_eq_zero_or_one y with rfl | rfl
      · exfalso; have h := congrFun (((mem_properClassOf_iff P₃ 2 _ _).mp hy).symm.trans
          profile_p3Coloring0) 0; simp at h
      · rfl
    rw [← heq, hy1, p3_hammingDist_formula]
    simp [wLeaf1]
  let M12 := (responseFrontier P₃ 2 ![1, 2]).sup id
  let M21 := (responseFrontier P₃ 2 ![2, 1]).sup id
  have hM12_12 : M12 ![1, 2] = (2 : WithTop ℕ) := by
    refine le_antisymm ?_ ?_
    · dsimp only [M12]
      rw [Finset.sup_apply]
      refine Finset.sup_le fun f hf ↦ ?_
      obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_responseFrontier hf
      dsimp only [id]
      rw [wordResponse_of_mem hp12]
      have hy0 : p3Coloring0 ∈ properClassOf P₃ 2 ![1, 2] :=
        (mem_properClassOf_iff P₃ 2 _ _).mpr profile_p3Coloring0
      have h0 : profile w 0 = 1 := by
        simpa using congrFun ((mem_wordClass_iff P₃ 2 _ w).mp hw) 0
      have hle := p3_hammingDist_y0_le_profile w
      rw [h0] at hle
      exact Nat.cast_le.mpr ((minProperDistWithProfile_le w hy0).trans hle)
    · obtain ⟨f, hf, hwf⟩ := exists_mem_responseFrontier_ge_wordResponse hwL0
      have h1 : (2 : WithTop ℕ) ≤ f ![1, 2] := by
        have h := hwf ![1, 2]
        rw [wordResponse_of_mem hp12, hd_wL0_y0] at h
        exact h
      exact h1.trans (Finset.le_sup (f := id) hf ![1, 2])
  have hM12_21 : M12 ![2, 1] = (3 : WithTop ℕ) := by
    refine le_antisymm ?_ ?_
    · dsimp only [M12]
      rw [Finset.sup_apply]
      refine Finset.sup_le fun f hf ↦ ?_
      obtain ⟨w, _, rfl⟩ := exists_word_of_mem_responseFrontier hf
      dsimp only [id]
      rw [wordResponse_of_mem hp21]
      have hy1 : p3Coloring1 ∈ properClassOf P₃ 2 ![2, 1] :=
        (mem_properClassOf_iff P₃ 2 _ _).mpr profile_p3Coloring1
      exact_mod_cast (minProperDistWithProfile_le w hy1).trans
        (hammingDist_le_card_fintype (x := w) (y := p3Coloring1))
    · obtain ⟨f, hf, hwf⟩ := exists_mem_responseFrontier_ge_wordResponse hwC0
      have h1 : (3 : WithTop ℕ) ≤ f ![2, 1] := by
        have h := hwf ![2, 1]
        rw [wordResponse_of_mem hp21, hd_wC0_y1] at h
        exact h
      exact h1.trans (Finset.le_sup (f := id) hf ![2, 1])
  have hM21_12 : M21 ![1, 2] = (3 : WithTop ℕ) := by
    refine le_antisymm ?_ ?_
    · dsimp only [M21]
      rw [Finset.sup_apply]
      refine Finset.sup_le fun f hf ↦ ?_
      obtain ⟨w, _, rfl⟩ := exists_word_of_mem_responseFrontier hf
      dsimp only [id]
      rw [wordResponse_of_mem hp12]
      have hy0 : p3Coloring0 ∈ properClassOf P₃ 2 ![1, 2] :=
        (mem_properClassOf_iff P₃ 2 _ _).mpr profile_p3Coloring0
      exact_mod_cast (minProperDistWithProfile_le w hy0).trans
        (hammingDist_le_card_fintype (x := w) (y := p3Coloring0))
    · obtain ⟨f, hf, hwf⟩ := exists_mem_responseFrontier_ge_wordResponse hwC1
      have h1 : (3 : WithTop ℕ) ≤ f ![1, 2] := by
        have h := hwf ![1, 2]
        rw [wordResponse_of_mem hp12, hd_wC1_y0] at h
        exact h
      exact h1.trans (Finset.le_sup (f := id) hf ![1, 2])
  have hM21_21 : M21 ![2, 1] = (2 : WithTop ℕ) := by
    refine le_antisymm ?_ ?_
    · dsimp only [M21]
      rw [Finset.sup_apply]
      refine Finset.sup_le fun f hf ↦ ?_
      obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_responseFrontier hf
      dsimp only [id]
      rw [wordResponse_of_mem hp21]
      have hy1 : p3Coloring1 ∈ properClassOf P₃ 2 ![2, 1] :=
        (mem_properClassOf_iff P₃ 2 _ _).mpr profile_p3Coloring1
      have h1 : profile w 1 = 1 := by
        simpa using congrFun ((mem_wordClass_iff P₃ 2 _ w).mp hw) 1
      have hle := p3_hammingDist_y1_le_profile w
      rw [h1] at hle
      exact Nat.cast_le.mpr ((minProperDistWithProfile_le w hy1).trans hle)
    · obtain ⟨f, hf, hwf⟩ := exists_mem_responseFrontier_ge_wordResponse hwL1
      have h1 : (2 : WithTop ℕ) ≤ f ![2, 1] := by
        have h := hwf ![2, 1]
        rw [wordResponse_of_mem hp21, hd_wL1_y1] at h
        exact h
      exact h1.trans (Finset.le_sup (f := id) hf ![2, 1])
  have hM12_top : ∀ u, u ≠ ![1, 2] → u ≠ ![2, 1] → M12 u = ⊤ := by
    intro u hu1 hu2
    have hnot : u ∉ feasibleProfilesOf P₃ 2 := by
      rw [mem_feasibleProfilesOf_p3Graph_iff]
      rintro (rfl | rfl)
      · exact hu1 rfl
      · exact hu2 rfl
    obtain ⟨f, hf, _⟩ := exists_mem_responseFrontier_ge_wordResponse hwC0
    obtain ⟨w, _, rfl⟩ := exists_word_of_mem_responseFrontier hf
    have hle : (⊤ : WithTop ℕ) ≤ M12 u := by
      calc (⊤ : WithTop ℕ) = wordResponse P₃ 2 w u := (wordResponse_of_notMem hnot w).symm
        _ ≤ M12 u := Finset.le_sup (f := id) hf u
    exact top_unique hle
  have hM21_top : ∀ v, v ≠ ![1, 2] → v ≠ ![2, 1] → M21 v = ⊤ := by
    intro v hv1 hv2
    have hnot : v ∉ feasibleProfilesOf P₃ 2 := by
      rw [mem_feasibleProfilesOf_p3Graph_iff]
      rintro (rfl | rfl)
      · exact hv1 rfl
      · exact hv2 rfl
    obtain ⟨f, hf, _⟩ := exists_mem_responseFrontier_ge_wordResponse hwC1
    obtain ⟨w, _, rfl⟩ := exists_word_of_mem_responseFrontier hf
    have hle : (⊤ : WithTop ℕ) ≤ M21 v := by
      calc (⊤ : WithTop ℕ) = wordResponse P₃ 2 w v := (wordResponse_of_notMem hnot w).symm
        _ ≤ M21 v := Finset.le_sup (f := id) hf v
    exact top_unique hle
  refine le_antisymm ?_ ?_
  · have hsum : (![1, 2] : Fin 2 → ℕ) + ![2, 1] = ![3, 3] := by
      ext i; fin_cases i <;> simp
    calc minPlusConv M12 M21 ![3, 3]
        ≤ M12 ![1, 2] + M21 ![2, 1] := by rw [← hsum]; exact minPlusConv_apply_le _ _
      _ = (4 : WithTop ℕ) := by rw [hM12_12, hM21_21]; rfl
  · obtain ⟨u, v, huv, hle⟩ := (minPlusConv_le_iff M12 M21 ![3, 3] _).mp le_rfl
    refine le_trans ?_ hle
    by_cases hu1 : u = ![1, 2]
    · subst hu1
      have hv : v = ![2, 1] := by
        ext i
        have hi := congrFun huv i
        fin_cases i <;> simp at hi ⊢ <;> omega
      rw [hv, hM12_12, hM21_21]
      rfl
    · by_cases hu2 : u = ![2, 1]
      · subst hu2
        have hv : v = ![1, 2] := by
          ext i
          have hi := congrFun huv i
          fin_cases i <;> simp at hi ⊢ <;> omega
        rw [hv, hM12_21, hM21_12]
        exact_mod_cast (by omega : 4 ≤ 3 + 3)
      · rw [hM12_top u hu1 hu2]
        simp

/-- Ordinary chromatic villainy of $2P_3 = P_3 \sqcup P_3$ equals $4$ (attained on the extreme
profiles $(2, 4)$ and $(4, 2)$, whereas the balanced profile $(3, 3)$ has repair radius $2$). -/
theorem villainy_two_P3 :
    villainy (completeBipartiteGraph (Fin 1) (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)) =
      4 := by
  let P₃ := p3Graph
  have hchr : (P₃ ⊕g P₃).chromaticNumber.toNat = 2 := by
    have h1 : P₃.chromaticNumber = 2 := by
      rw [SimpleGraph.chromaticNumber_eq_two_iff]
      refine ⟨SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 1) (Fin 2), ?_⟩
      intro hbot
      have hadj : P₃.Adj (.inl 0) (.inr 0) := by simp [P₃, p3Graph]
      rw [hbot] at hadj
      simp at hadj
    simp [SimpleGraph.chromaticNumber_sum, h1]
  rw [villainy_eq_sup_of_chromaticNumber_toNat _ hchr]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_feasibleProfilesOf_sum_iff P₃ P₃ 2 p).mp hp
    rcases (mem_feasibleProfilesOf_p3Graph_iff u).mp hu with rfl | rfl <;>
      rcases (mem_feasibleProfilesOf_p3Graph_iff v).mp hv with rfl | rfl
    · change repairRadiusOf (P₃ ⊕g P₃) 2 (![1, 2] + ![1, 2]) ≤ 4
      refine Finset.sup_le fun wGH hwGH ↦ ?_
      let w : Fin 1 ⊕ Fin 2 → Fin 2 := fun x ↦ wGH (.inl x)
      let z : Fin 1 ⊕ Fin 2 → Fin 2 := fun x ↦ wGH (.inr x)
      have hwGH_eq : wGH = Sum.elim w z := by ext (x | x) <;> rfl
      have hsum0 : profile w 0 + profile z 0 = 2 := by
        have h := congrFun ((mem_wordClass_iff (P₃ ⊕g P₃) 2 _ wGH).mp hwGH) 0
        rw [hwGH_eq, profile_sumElim, Pi.add_apply] at h
        simpa using h
      have hc00 : p3Coloring0.sum p3Coloring0 ∈ properClassOf (P₃ ⊕g P₃) 2 (![1, 2] + ![1, 2]) := by
        rw [mem_properClassOf_iff, show ((p3Coloring0.sum p3Coloring0 : _ → Fin 2)) =
          Sum.elim p3Coloring0 p3Coloring0 from rfl, profile_sumElim, profile_p3Coloring0]
      refine (minProperDistWithProfile_le wGH hc00).trans ?_
      rw [hwGH_eq, show ((p3Coloring0.sum p3Coloring0 : _ → Fin 2)) =
        Sum.elim p3Coloring0 p3Coloring0 from rfl, TauCeti.hammingDist_sumElim]
      have h1 := p3_hammingDist_y0_le_profile w
      have h2 := p3_hammingDist_y0_le_profile z
      omega
    · have heq : (![1, 2] : Fin 2 → ℕ) + ![2, 1] = ![3, 3] := by ext i; fin_cases i <;> simp
      rw [heq, repairRadiusOf_two_P3_three_three]
      omega
    · have heq : (![2, 1] : Fin 2 → ℕ) + ![1, 2] = ![3, 3] := by ext i; fin_cases i <;> simp
      rw [heq, repairRadiusOf_two_P3_three_three]
      omega
    · change repairRadiusOf (P₃ ⊕g P₃) 2 (![2, 1] + ![2, 1]) ≤ 4
      refine Finset.sup_le fun wGH hwGH ↦ ?_
      let w : Fin 1 ⊕ Fin 2 → Fin 2 := fun x ↦ wGH (.inl x)
      let z : Fin 1 ⊕ Fin 2 → Fin 2 := fun x ↦ wGH (.inr x)
      have hwGH_eq : wGH = Sum.elim w z := by ext (x | x) <;> rfl
      have hsum1 : profile w 1 + profile z 1 = 2 := by
        have h := congrFun ((mem_wordClass_iff (P₃ ⊕g P₃) 2 _ wGH).mp hwGH) 1
        rw [hwGH_eq, profile_sumElim, Pi.add_apply] at h
        simpa using h
      have hc11 : p3Coloring1.sum p3Coloring1 ∈ properClassOf (P₃ ⊕g P₃) 2 (![2, 1] + ![2, 1]) := by
        rw [mem_properClassOf_iff, show ((p3Coloring1.sum p3Coloring1 : _ → Fin 2)) =
          Sum.elim p3Coloring1 p3Coloring1 from rfl, profile_sumElim, profile_p3Coloring1]
      refine (minProperDistWithProfile_le wGH hc11).trans ?_
      rw [hwGH_eq, show ((p3Coloring1.sum p3Coloring1 : _ → Fin 2)) =
        Sum.elim p3Coloring1 p3Coloring1 from rfl, TauCeti.hammingDist_sumElim]
      have h1 := p3_hammingDist_y1_le_profile w
      have h2 := p3_hammingDist_y1_le_profile z
      omega
  · let w₁ : Fin 1 ⊕ Fin 2 → Fin 2 := fun _ ↦ 1
    let z₁ : Fin 1 ⊕ Fin 2 → Fin 2 := p3Coloring1
    let wGH : (Fin 1 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 2) → Fin 2 := Sum.elim w₁ z₁
    have hw₁_prof : profile w₁ = ![0, 3] := by
      ext i; fin_cases i <;> (rw [p3_profile_formula]; simp [w₁])
    have hwGH_prof : profile wGH = ![2, 4] := by
      rw [profile_sumElim, hw₁_prof, profile_p3Coloring1]
      ext i; fin_cases i <;> simp
    have hp24 : (![2, 4] : Fin 2 → ℕ) ∈ feasibleProfilesOf (P₃ ⊕g P₃) 2 := by
      refine (mem_feasibleProfilesOf_iff (P₃ ⊕g P₃) 2 _).mpr ⟨p3Coloring0.sum p3Coloring0, ?_⟩
      rw [show ((p3Coloring0.sum p3Coloring0 : _ → Fin 2)) =
        Sum.elim p3Coloring0 p3Coloring0 from rfl, profile_sumElim, profile_p3Coloring0]
      ext i; fin_cases i <;> simp
    obtain ⟨y, hy, heq⟩ := exists_properClassOf_hammingDist_eq hp24 wGH
    have hy00 : y = p3Coloring0.sum p3Coloring0 := by
      have hy_prof := (mem_properClassOf_iff (P₃ ⊕g P₃) 2 _ y).mp hy
      rcases p3Coloring_eq_zero_or_one y.sumLeft with hL | hL <;>
        rcases p3Coloring_eq_zero_or_one y.sumRight with hR | hR
      · refine DFunLike.ext y (p3Coloring0.sum p3Coloring0) fun x ↦ ?_
        cases x with
        | inl v => exact congrFun (congrArg DFunLike.coe hL) v
        | inr v => exact congrFun (congrArg DFunLike.coe hR) v
      · exfalso
        have hcoe : (y : _ → Fin 2) = Sum.elim p3Coloring0 p3Coloring1 := by
          funext x
          cases x with
          | inl v => exact congrFun (congrArg DFunLike.coe hL) v
          | inr v => exact congrFun (congrArg DFunLike.coe hR) v
        rw [hcoe, profile_sumElim, profile_p3Coloring0, profile_p3Coloring1] at hy_prof
        have h0 := congrFun hy_prof 0
        simp at h0
      · exfalso
        have hcoe : (y : _ → Fin 2) = Sum.elim p3Coloring1 p3Coloring0 := by
          funext x
          cases x with
          | inl v => exact congrFun (congrArg DFunLike.coe hL) v
          | inr v => exact congrFun (congrArg DFunLike.coe hR) v
        rw [hcoe, profile_sumElim, profile_p3Coloring1, profile_p3Coloring0] at hy_prof
        have h0 := congrFun hy_prof 0
        simp at h0
      · exfalso
        have hcoe : (y : _ → Fin 2) = Sum.elim p3Coloring1 p3Coloring1 := by
          funext x
          cases x with
          | inl v => exact congrFun (congrArg DFunLike.coe hL) v
          | inr v => exact congrFun (congrArg DFunLike.coe hR) v
        rw [hcoe, profile_sumElim, profile_p3Coloring1] at hy_prof
        have h0 := congrFun hy_prof 0
        simp at h0
    have hd : hammingDist wGH (p3Coloring0.sum p3Coloring0) = 4 := by
      rw [show ((p3Coloring0.sum p3Coloring0 : _ → Fin 2)) =
        Sum.elim p3Coloring0 p3Coloring0 from rfl, TauCeti.hammingDist_sumElim,
        p3_hammingDist_formula, p3_hammingDist_formula]
      simp [w₁, z₁]
    have hmin : minProperDistWithProfile (P₃ ⊕g P₃) 2 ![2, 4] wGH = 4 := by
      rw [← heq, hy00, hd]
    calc 4 = minProperDistWithProfile (P₃ ⊕g P₃) 2 ![2, 4] wGH := hmin.symm
      _ ≤ repairRadiusOf (P₃ ⊕g P₃) 2 ![2, 4] :=
        hwGH_prof ▸ minProperDistWithProfile_le_repairRadiusOf
      _ ≤ (feasibleProfilesOf (P₃ ⊕g P₃) 2).sup (repairRadiusOf (P₃ ⊕g P₃) 2) :=
        Finset.le_sup hp24

/-! ### Sublevel sets, budget covers, and equality characterization -/

/-- The sublevel set $\mathcal L_f(j) = \{\mathbf p : f(\mathbf p) \le j\}$ of a response function
`f` at integer threshold `j` (empty for `j < 0`). -/
noncomputable def sublevelSet {k : ℕ} (f : ResponseFn k) (j : ℤ) : Finset (Fin k → ℕ) := by
  classical
  exact if hfin : {p : Fin k → ℕ | 0 ≤ j ∧ f p ≤ (j.toNat : WithTop ℕ)}.Finite then
    hfin.toFinset
  else ∅

lemma sublevelSet_of_neg {k : ℕ} (f : ResponseFn k) {j : ℤ} (hj : j < 0) :
    sublevelSet f j = ∅ := by
  classical
  have hemp : {p : Fin k → ℕ | 0 ≤ j ∧ f p ≤ (j.toNat : WithTop ℕ)} = ∅ := by
    ext p
    simp [not_le.mpr hj]
  have hfin : {p : Fin k → ℕ | 0 ≤ j ∧ f p ≤ (j.toNat : WithTop ℕ)}.Finite :=
    hemp ▸ Set.finite_empty
  simp only [sublevelSet, hfin, ↓reduceDIte]
  ext p
  simp [hemp]

lemma mem_sublevelSet_iff_of_finite {k : ℕ} {f : ResponseFn k} {j : ℤ}
    (hfin : {p : Fin k → ℕ | f p ≤ (j.toNat : WithTop ℕ)}.Finite) (p : Fin k → ℕ) :
    p ∈ sublevelSet f j ↔ 0 ≤ j ∧ f p ≤ (j.toNat : WithTop ℕ) := by
  classical
  have hfin' : {p : Fin k → ℕ | 0 ≤ j ∧ f p ≤ (j.toNat : WithTop ℕ)}.Finite :=
    hfin.subset fun _ h ↦ h.2
  simp only [sublevelSet, hfin', ↓reduceDIte, Set.Finite.mem_toFinset]
  rfl

lemma mem_sublevelSet_wordResponse_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (w : V → Fin k) (j : ℤ) (p : Fin k → ℕ) :
    p ∈ sublevelSet (wordResponse G k w) j ↔
      0 ≤ j ∧ wordResponse G k w p ≤ (j.toNat : WithTop ℕ) := by
  refine mem_sublevelSet_iff_of_finite ?_ p
  refine (feasibleProfilesOf G k).finite_toSet.subset fun q hq ↦ ?_
  change wordResponse G k w q ≤ (j.toNat : WithTop ℕ) at hq
  rw [Finset.mem_coe, ← wordResponse_ne_top_iff G k w q]
  intro htop
  rw [htop] at hq
  exact WithTop.natCast_ne_top j.toNat (top_le_iff.mp hq)

lemma mem_sublevelSet_of_mem_responseFrontier {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {a : Fin k → ℕ} {f : ResponseFn k} (hf : f ∈ responseFrontier G k a)
    (j : ℤ) (p : Fin k → ℕ) :
    p ∈ sublevelSet f j ↔ 0 ≤ j ∧ f p ≤ (j.toNat : WithTop ℕ) := by
  obtain ⟨w, _, rfl⟩ := exists_word_of_mem_responseFrontier hf
  exact mem_sublevelSet_wordResponse_iff G k w j p

/-- The budget cover $\mathcal K_L(f, g) = \bigcup_{j=0}^L (\mathcal L_f(j) + \mathcal L_g(L - j))$
for integer budget `L` (empty for `L < 0`). -/
noncomputable def budgetCover {k : ℕ} (f g : ResponseFn k) (L : ℤ) : Finset (Fin k → ℕ) := by
  classical
  exact if 0 ≤ L then
    (Finset.range (L.toNat + 1)).biUnion fun j ↦
      (sublevelSet f (j : ℤ) ×ˢ sublevelSet g (L - (j : ℤ))).image fun pq ↦ pq.1 + pq.2
  else ∅

lemma budgetCover_of_neg {k : ℕ} (f g : ResponseFn k) {L : ℤ} (hL : L < 0) :
    budgetCover f g L = ∅ := by
  classical
  simp [budgetCover, not_le.mpr hL]

@[simp]
lemma budgetCover_neg_one {k : ℕ} (f g : ResponseFn k) :
    budgetCover f g (-1) = ∅ :=
  budgetCover_of_neg f g (by omega)

lemma mem_budgetCover_iff_minPlusConv_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {α β : Fin k → ℕ}
    {f g : ResponseFn k} (hf : f ∈ responseFrontier G k α) (hg : g ∈ responseFrontier H k β)
    (L : ℤ) (m : Fin k → ℕ) :
    m ∈ budgetCover f g L ↔ 0 ≤ L ∧ minPlusConv f g m ≤ (L.toNat : WithTop ℕ) := by
  classical
  by_cases hL : 0 ≤ L
  · rw [budgetCover, ite_eq_left_iff.mpr (fun h ↦ absurd hL h)]
    simp only [hL, true_and, mem_biUnion, mem_range, mem_image, mem_product,
      mem_sublevelSet_of_mem_responseFrontier hf, mem_sublevelSet_of_mem_responseFrontier hg]
    constructor
    · rintro ⟨j, hj, ⟨p, q⟩, ⟨⟨_, hfp⟩, ⟨_, hgq⟩⟩, rfl⟩
      have hj_le : j ≤ L.toNat := Nat.lt_succ_iff.mp hj
      have hsub : (L - (j : ℤ)).toNat = L.toNat - j := by omega
      rw [Int.toNat_natCast] at hfp
      rw [hsub] at hgq
      calc minPlusConv f g (p + q)
          ≤ f p + g q := minPlusConv_apply_le f g
        _ ≤ (j : WithTop ℕ) + ((L.toNat - j : ℕ) : WithTop ℕ) := add_le_add hfp hgq
        _ = (L.toNat : WithTop ℕ) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hj_le]
    · intro hle
      obtain ⟨p, q, hpq, hsum⟩ := (minPlusConv_le_iff f g m _).mp hle
      have hfp_ne : f p ≠ ⊤ := by
        intro htop; rw [htop, top_add] at hsum
        exact WithTop.natCast_ne_top L.toNat (top_le_iff.mp hsum)
      have hgq_ne : g q ≠ ⊤ := by
        intro htop; rw [htop, add_top] at hsum
        exact WithTop.natCast_ne_top L.toNat (top_le_iff.mp hsum)
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfp_ne
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hgq_ne
      rw [← ha, ← hb, ← WithTop.coe_add] at hsum
      have hsum_nat : a + b ≤ L.toNat := WithTop.coe_le_coe.mp hsum
      have ha_lt : a < L.toNat + 1 := by omega
      have hsub : (L - (a : ℤ)).toNat = L.toNat - a := by omega
      refine ⟨a, ha_lt, (p, q), ⟨⟨Int.natCast_nonneg a, ?_⟩, ⟨by omega, ?_⟩⟩, hpq⟩
      · rw [Int.toNat_natCast, ← ha]
        exact le_rfl
      · rw [hsub, ← hb]
        exact Nat.cast_le.mpr (by omega)
  · have hlt : L < 0 := not_le.mp hL
    simp [budgetCover_of_neg f g hlt, hL]

/-- Upper-bound characterization for disjoint unions: $B(G \sqcup H) \le L$ if and only if every
summed source profile $\boldsymbol\alpha + \boldsymbol\beta \in \mathcal M_k(G \sqcup H)$ is
covered by $\mathcal K_L(f, g)$ for all $f \in \mathcal R_k(G, \boldsymbol\alpha)$ and
$g \in \mathcal R_k(H, \boldsymbol\beta)$. -/
theorem villainy_sum_le_iff {V W : Type*} [Fintype V] [Fintype W] [Nonempty (V ⊕ W)]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ}
    (hk : (G ⊕g H).chromaticNumber.toNat = k) (L : ℕ) :
    villainy (G ⊕g H) ≤ L ↔
      ∀ α ∈ allProfiles G k, ∀ β ∈ allProfiles H k,
        α + β ∈ feasibleProfilesOf (G ⊕g H) k →
        ∀ f ∈ responseFrontier G k α, ∀ g ∈ responseFrontier H k β,
          α + β ∈ budgetCover f g L := by
  rw [← Nat.cast_le (α := WithTop ℕ), villainy_eq_sup_responseFrontier (G ⊕g H) hk]
  simp only [Finset.sup_le_iff]
  constructor
  · intro h α hα β hβ hab f hf g hg
    rw [mem_budgetCover_iff_minPlusConv_le hf hg (L : ℤ) (α + β)]
    refine ⟨Int.natCast_nonneg L, ?_⟩
    rw [Int.toNat_natCast]
    have hunion_mem : minPlusConv f g ∈ convFrontierSplits G H k (α + β) :=
      (mem_convFrontierSplits_iff G H k (α + β) _).mpr
        ⟨α, hα, β, hβ, rfl, f, hf, g, hg, rfl⟩
    obtain ⟨h', hh', hle⟩ := exists_maximalResponse_ge hunion_mem
    rw [← responseFrontier_sum G H k (α + β)] at hh'
    exact (hle (α + β)).trans (h (α + β) hab h' hh')
  · intro h a ha hGH hhGH
    rw [responseFrontier_sum G H k a, mem_maximalResponses_iff,
      mem_convFrontierSplits_iff] at hhGH
    obtain ⟨⟨α, hα, β, hβ, rfl, f, hf, g, hg, rfl⟩, _⟩ := hhGH
    have hcov := h α hα β hβ ha f hf g hg
    rw [mem_budgetCover_iff_minPlusConv_le hf hg (L : ℤ) (α + β), Int.toNat_natCast] at hcov
    exact hcov.2

private lemma villainy_sum_le_int_iff {V W : Type*} [Fintype V] [Fintype W] [Nonempty (V ⊕ W)]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ}
    (hk : (G ⊕g H).chromaticNumber.toNat = k) (L : ℤ) :
    (villainy (G ⊕g H) : ℤ) ≤ L ↔
      ∀ α ∈ allProfiles G k, ∀ β ∈ allProfiles H k,
        α + β ∈ feasibleProfilesOf (G ⊕g H) k →
        ∀ f ∈ responseFrontier G k α, ∀ g ∈ responseFrontier H k β,
          α + β ∈ budgetCover f g L := by
  by_cases hL : 0 ≤ L
  · have hcast : (villainy (G ⊕g H) : ℤ) ≤ L ↔ villainy (G ⊕g H) ≤ L.toNat := by omega
    have hLeq : ((L.toNat : ℕ) : ℤ) = L := Int.toNat_of_nonneg hL
    rw [hcast, villainy_sum_le_iff G H hk L.toNat, hLeq]
  · have hlt : L < 0 := not_le.mp hL
    have hlhs : ¬ ((villainy (G ⊕g H) : ℤ) ≤ L) := by omega
    have hne_top : (G ⊕g H).chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G ⊕g H).chromaticNumber_le_card
    have hcol : (G ⊕g H).Colorable k := hk ▸ colorable_of_chromaticNumber_ne_top hne_top
    obtain ⟨a, ha⟩ := (feasibleProfilesOf_nonempty_iff (G ⊕g H) k).mpr hcol
    obtain ⟨α, hαf, β, hβf, rfl⟩ := (mem_feasibleProfilesOf_sum_iff G H k a).mp ha
    have hα : α ∈ allProfiles G k := feasibleProfilesOf_subset_allProfiles G k hαf
    have hβ : β ∈ allProfiles H k := feasibleProfilesOf_subset_allProfiles H k hβf
    obtain ⟨w, hw⟩ := wordClass_nonempty_of_mem_allProfiles hα
    obtain ⟨z, hz⟩ := wordClass_nonempty_of_mem_allProfiles hβ
    obtain ⟨f, hf, _⟩ := exists_mem_responseFrontier_ge_wordResponse hw
    obtain ⟨g, hg, _⟩ := exists_mem_responseFrontier_ge_wordResponse hz
    have hrhs : ¬ (∀ α ∈ allProfiles G k, ∀ β ∈ allProfiles H k,
        α + β ∈ feasibleProfilesOf (G ⊕g H) k →
        ∀ f ∈ responseFrontier G k α, ∀ g ∈ responseFrontier H k β,
          α + β ∈ budgetCover f g L) := by
      intro hall
      have hmem := hall α hα β hβ ha f hf g hg
      rw [budgetCover_of_neg f g hlt] at hmem
      exact notMem_empty _ hmem
    exact iff_of_false hlhs hrhs

/-- Exact equality criterion under disjoint union: for $L = B(G) + B(H)$, we have
$B(G \sqcup H) = B(G) + B(H)$ if and only if $\boldsymbol\alpha + \boldsymbol\beta \in
\mathcal K_L(f, g)$ holds for every feasible pair at budget $L$ and fails for at least one such
pair at budget $L - 1$. -/
theorem villainy_sum_eq_add_iff {V W : Type*} [Fintype V] [Fintype W] [Nonempty (V ⊕ W)]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ}
    (hk : (G ⊕g H).chromaticNumber.toNat = k) :
    villainy (G ⊕g H) = villainy G + villainy H ↔
      (∀ α ∈ allProfiles G k, ∀ β ∈ allProfiles H k,
        α + β ∈ feasibleProfilesOf (G ⊕g H) k →
        ∀ f ∈ responseFrontier G k α, ∀ g ∈ responseFrontier H k β,
          α + β ∈ budgetCover f g ((villainy G + villainy H : ℕ) : ℤ)) ∧
      (∃ α ∈ allProfiles G k, ∃ β ∈ allProfiles H k,
        α + β ∈ feasibleProfilesOf (G ⊕g H) k ∧
        ∃ f ∈ responseFrontier G k α, ∃ g ∈ responseFrontier H k β,
          α + β ∉ budgetCover f g (((villainy G + villainy H : ℕ) : ℤ) - 1)) := by
  let L : ℤ := ((villainy G + villainy H : ℕ) : ℤ)
  have heq : villainy (G ⊕g H) = villainy G + villainy H ↔
      (villainy (G ⊕g H) : ℤ) ≤ L ∧ ¬ ((villainy (G ⊕g H) : ℤ) ≤ L - 1) := by
    dsimp [L]
    omega
  rw [heq, villainy_sum_le_int_iff G H hk L, villainy_sum_le_int_iff G H hk (L - 1)]
  push Not
  rfl

end ResponseFunctions
end Papers.arxiv_2610_13556
