module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.ConfinementSeq
public import Mathlib.Data.List.Destutter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Sector-Filled Sequence Confinement

This module formalizes the alternating-run confinement theorem for separated even-gap sequences in
`{0, ..., N}`, together with nested confinement, quantitative relaxed confinement, and the
interlacing sharpness witness.

## Main declarations

- `Papers.arxiv_2610_03763.runCount`: alternating run count in `(S ∪ T).sort`.
- `Papers.arxiv_2610_03763.runCount_def`, `Papers.arxiv_2610_03763.runCount_comm`,
  `Papers.arxiv_2610_03763.runCount_rev`, `Papers.arxiv_2610_03763.runCount_sub`: unfolding,
  symmetry, order-reversal, and left-shift invariance of `runCount`.
- `Papers.arxiv_2610_03763.runCount_le_four`,
  `Papers.arxiv_2610_03763.confinement_of_nested_of_isSectorFilled`,
  `Papers.arxiv_2610_03763.relaxed_confinement_of_runCount_eq_four`,
  `Papers.arxiv_2610_03763.relaxed_confinement`, `Papers.arxiv_2610_03763.runCount_ne_four`,
  `Papers.arxiv_2610_03763.confinement_of_isSectorFilled_of_hasLengthBound`: five-runs lemma,
  nested confinement, quantitative relaxed four-run bound, four-runs exclusion, and confinement.
- `Papers.arxiv_2610_03763.remark_S_isExactSectorFilled`,
  `Papers.arxiv_2610_03763.remark_T_isExactSectorFilled`,
  `Papers.arxiv_2610_03763.remark_sep`, `Papers.arxiv_2610_03763.remark_runCount`,
  `Papers.arxiv_2610_03763.remark_overlap`,
  `Papers.arxiv_2610_03763.remark_not_hasLengthBound_S`,
  `Papers.arxiv_2610_03763.remark_not_hasLengthBound_T`,
  `Papers.arxiv_2610_03763.remark_hasRelaxedLengthBound_S`,
  `Papers.arxiv_2610_03763.remark_hasRelaxedLengthBound_T`: length-bound sharpness witness at
  `N = 10` (`ε = δ = 2`).

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
- `\label{lem:five-runs}`, `\label{fig:five-runs}`: `runCount_le_four`,
  `confinement_of_nested_of_isSectorFilled`.
- `\label{lem:four-runs}`: `runCount_ne_four`.
- `\label{thm:confinement}`, `\label{eq:confinement}`:
  `confinement_of_isSectorFilled_of_hasLengthBound`.
- `\label{rem:length-needed}`: `remark_S_isExactSectorFilled`, `remark_T_isExactSectorFilled`,
  `remark_sep`, `remark_runCount`, `remark_overlap`, `remark_not_hasLengthBound_S`,
  `remark_not_hasLengthBound_T`.
- `\label{eq:relaxed-confinement}`: `relaxed_confinement_of_runCount_eq_four`,
  `relaxed_confinement`, `remark_hasRelaxedLengthBound_S`, `remark_hasRelaxedLengthBound_T`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03763

private theorem getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(hl ▸ hi) := by subst hl; rfl

private theorem mem_getElem_of_list_eq {α : Type*} {l₁ l₂ : List (List α)} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) {x : α} (hx : x ∈ l₁[i]'hi) : x ∈ l₂[i]'(hl ▸ hi) := by
  subst hl; exact hx

private theorem sort_getElem_lt {S : Finset ℕ} {i j : ℕ}
    (hi : i < (S.sort (· ≤ ·)).length) (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i]'hi < (S.sort (· ≤ ·))[j]'hj :=
  (S.sortedLT_sort).getElem_lt_getElem_of_lt hij

private theorem min'_image_sub_right {c : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (· - c)).min' (hS.image _) = S.min' hS - c :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S hS)))
    (Finset.le_min' _ _ _ fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.sub_le_sub_right (Finset.min'_le S x hx) c)

private theorem max'_image_sub_right {c : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (· - c)).max' (hS.image _) = S.max' hS - c :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.sub_le_sub_right (Finset.le_max' S x hx) c)
    (Finset.le_max' (S.image (· - c)) (S.max' hS - c)
      (Finset.mem_image_of_mem _ (Finset.max'_mem S hS)))

/-! ### Alternating run counts and monochromatic block decomposition -/

/-- Number of maximal alternating runs in `(S ∪ T).sort` labeled by membership in `S`. -/
def runCount (S T : Finset ℕ) : ℕ :=
  ((((S ∪ T).sort (· ≤ ·)).map (fun x => decide (x ∈ S))).destutter (· ≠ ·)).length

/-- Unfolding lemma for `runCount`. -/
theorem runCount_def {S T : Finset ℕ} :
    runCount S T =
      ((((S ∪ T).sort (· ≤ ·)).map (fun x => decide (x ∈ S))).destutter (· ≠ ·)).length := rfl

private theorem length_destutter_ne_reverse (l : List Bool) :
    (l.reverse.destutter (· ≠ ·)).length = (l.destutter (· ≠ ·)).length := by
  have hle : ∀ m : List Bool,
      (m.destutter (· ≠ ·)).length ≤ (m.reverse.destutter (· ≠ ·)).length := fun m => by
    have hsub := List.reverse_sublist.mpr (m.destutter_sublist (· ≠ ·))
    have hch : ((m.destutter (· ≠ ·)).reverse).IsChain (· ≠ ·) := by
      rw [List.isChain_reverse]; exact (m.isChain_destutter (· ≠ ·)).imp (fun _ _ h => h.symm)
    simpa only [List.length_reverse] using hch.length_le_length_destutter_ne hsub
  exact le_antisymm (by simpa using hle l.reverse) (hle l)

/-- For disjoint sets, `runCount` is symmetric. -/
theorem runCount_comm {S T : Finset ℕ} (hdisj : Disjoint S T) : runCount S T = runCount T S := by
  rw [runCount_def, runCount_def, Finset.union_comm]
  have hmap : ((T ∪ S).sort (· ≤ ·)).map (fun x => decide (x ∈ S)) =
      (((T ∪ S).sort (· ≤ ·)).map (fun x => decide (x ∈ T))).map Bool.not := by
    rw [List.map_map]; refine List.map_congr_left fun x hx => ?_
    rcases Finset.mem_union.mp ((Finset.mem_sort (· ≤ ·)).mp hx) with h | h
    · simp [h, Finset.disjoint_right.mp hdisj h]
    · simp [h, Finset.disjoint_left.mp hdisj h]
  have hnot : Function.Injective Bool.not := fun a b h => by cases a <;> cases b <;> simp_all
  rw [hmap, ← List.map_destutter_ne _ hnot, List.length_map]

/-- Order reversal preserves `runCount`. -/
theorem runCount_rev {N : ℕ} {S T : Finset ℕ} (hS : S ⊆ Finset.Iic N) (hT : T ⊆ Finset.Iic N) :
    runCount (S.image (N - ·)) (T.image (N - ·)) = runCount S T := by
  rw [runCount_def, runCount_def, ← Finset.image_union,
    sort_image_sub_left (Finset.union_subset hS hT), List.map_map, List.map_reverse]
  have hcongr : List.map ((fun x => decide (x ∈ S.image (N - ·))) ∘ (N - ·))
      ((S ∪ T).sort (· ≤ ·)) = List.map (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·)) := by
    refine List.map_congr_left fun x hx => ?_
    have := Finset.mem_Iic.mp (Finset.union_subset hS hT ((Finset.mem_sort (· ≤ ·)).mp hx))
    simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ => by
        have := Finset.mem_Iic.mp (hS hy)
        rw [← (by omega : y = x)]; exact hy,
      fun hxS => ⟨x, hxS, rfl⟩⟩
  rw [hcongr, length_destutter_ne_reverse]

/-- Shifting left preserves `runCount`. -/
theorem runCount_sub {c : ℕ} {S T : Finset ℕ} (hcS : ∀ x ∈ S, c ≤ x) (hcT : ∀ y ∈ T, c ≤ y) :
    runCount (S.image (· - c)) (T.image (· - c)) = runCount S T := by
  have hcU : ∀ x ∈ S ∪ T, c ≤ x := fun x hx => (Finset.mem_union.mp hx).elim (hcS x) (hcT x)
  rw [runCount_def, runCount_def, ← Finset.image_union, sort_image_sub_right hcU, List.map_map]
  have hcongr : List.map ((fun x => decide (x ∈ S.image (· - c))) ∘ (· - c))
      ((S ∪ T).sort (· ≤ ·)) = List.map (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·)) := by
    refine List.map_congr_left fun x hx => ?_
    have := hcU x ((Finset.mem_sort (· ≤ ·)).mp hx)
    simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ => by
        have := hcS y hy
        rw [← (by omega : y = x)]; exact hy,
      fun hxS => ⟨x, hxS, rfl⟩⟩
  rw [hcongr]

private def consRun (p : ℕ → Bool) (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | b :: bs => match b with
    | [] => [[x]]
    | y :: _ => if p x = p y then (x :: b) :: bs else [x] :: b :: bs

private def splitRuns (p : ℕ → Bool) : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => consRun p x (splitRuns p xs)

private theorem splitRuns_spec (p : ℕ → Bool) (l : List ℕ) :
    (splitRuns p l).flatten = l ∧ (∀ b ∈ splitRuns p l, b ≠ []) ∧
      (∀ b ∈ splitRuns p l, ∃ c : Bool, ∀ z ∈ b, p z = c) ∧
      (splitRuns p l).IsChain (fun b₁ b₂ => ∀ x ∈ b₁, ∀ y ∈ b₂, p x ≠ p y) ∧
      (splitRuns p l).map (fun b => b.head?.map p) = ((l.map p).destutter (· ≠ ·)).map some := by
  induction l with
  | nil => simp [splitRuns]
  | cons x xs ih =>
    rcases ih with ⟨hflat, hne, hconst, hch, hhead⟩
    cases xs with
    | nil => simp [splitRuns, consRun]
    | cons z zs =>
      cases h : splitRuns p (z :: zs) with
      | nil => rw [h] at hflat; simp at hflat
      | cons b bs =>
        cases b with
        | nil => exfalso; exact hne [] (h ▸ List.mem_cons_self) rfl
        | cons y ys =>
          have hyz : y = z := by
            rw [h] at hflat
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            exact hflat.1
          subst hyz; rw [h] at hflat hne hconst hch hhead
          obtain ⟨cy, hcy⟩ := hconst (y :: ys) List.mem_cons_self
          have hpy : p y = cy := hcy y List.mem_cons_self
          change (consRun p x (splitRuns p (y :: zs))).flatten = _ ∧
            (∀ b ∈ consRun p x (splitRuns p (y :: zs)), b ≠ []) ∧
            (∀ b ∈ consRun p x (splitRuns p (y :: zs)), ∃ c, ∀ z ∈ b, p z = c) ∧
            (consRun p x (splitRuns p (y :: zs))).IsChain _ ∧
            (consRun p x (splitRuns p (y :: zs))).map (fun b => b.head?.map p) = _
          rw [h]; simp only [consRun]; split_ifs with heq
          · refine ⟨by simp [← hflat], fun c hc => (List.mem_cons.mp hc).elim
              (fun e => e ▸ List.cons_ne_nil _ _) (hne c ∘ List.mem_cons_of_mem _),
              fun c hc => (List.mem_cons.mp hc).elim
                (fun e => ⟨cy, fun u hu => by
                  subst e
                  exact (List.mem_cons.mp hu).elim (fun e' => e' ▸ heq.trans hpy) (hcy u)⟩)
                (fun hm => hconst c (List.mem_cons_of_mem _ hm)), ?_, ?_⟩
            · cases bs with
              | nil => simp
              | cons d ds =>
                rw [List.isChain_cons_cons] at hch ⊢
                refine ⟨fun u hu v hv => (List.mem_cons.mp hu).elim
                  (fun e => by rw [e, heq]; exact hch.1 y List.mem_cons_self v hv)
                  (fun hu' => hch.1 u hu' v hv), hch.2⟩
            · simp only [List.map_cons, List.head?_cons, Option.map_some] at hhead ⊢
              rw [heq, hhead, List.destutter_cons_cons]; simp [← List.destutter_cons']
          · refine ⟨by simp [← hflat], fun c hc => (List.mem_cons.mp hc).elim
              (fun e => e ▸ List.cons_ne_nil _ _) (hne c),
              fun c hc => (List.mem_cons.mp hc).elim (fun e => ⟨p x, by simp [e]⟩) (hconst c),
              List.isChain_cons_cons.mpr ⟨fun u hu v hv => by
                simp only [List.mem_singleton] at hu
                subst hu; rw [hcy v hv, ← hpy]; exact heq, hch⟩, ?_⟩
            simp only [List.map_cons, List.head?_cons, Option.map_some] at hhead ⊢
            rw [hhead, List.destutter_cons_cons]; simp [heq, ← List.destutter_cons']

private theorem splitRuns_ne_nil (p : ℕ → Bool) (l : List ℕ) : ∀ b ∈ splitRuns p l, b ≠ [] :=
  (splitRuns_spec p l).2.1

private theorem splitRuns_flatten (p : ℕ → Bool) (l : List ℕ) : (splitRuns p l).flatten = l :=
  (splitRuns_spec p l).1

private theorem splitRuns_length (p : ℕ → Bool) (l : List ℕ) :
    (splitRuns p l).length = ((l.map p).destutter (· ≠ ·)).length := by
  simpa only [List.length_map] using congrArg List.length (splitRuns_spec p l).2.2.2.2

private theorem splitRuns_pairwise_lt {p : ℕ → Bool} {l : List ℕ} (hl : l.SortedLT) :
    ∀ ⦃i j : ℕ⦄ (hi : i < (splitRuns p l).length) (hj : j < (splitRuns p l).length),
      i < j → ∀ x ∈ (splitRuns p l)[i]'hi, ∀ y ∈ (splitRuns p l)[j]'hj, x < y := by
  have hpf := List.pairwise_flatten.mp (by rw [splitRuns_flatten p l]; exact hl.pairwise)
  intro i j hi hj hij x hx y hy; exact (List.pairwise_iff_getElem.mp hpf.2) i j hi hj hij x hx y hy

private abbrev runBlocks (S T : Finset ℕ) : List (List ℕ) :=
  splitRuns (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·))

private theorem runBlocks_length_eq (S T : Finset ℕ) : (runBlocks S T).length = runCount S T :=
  splitRuns_length _ _

private theorem mem_runBlocks_of_mem {S T : Finset ℕ} {x : ℕ} (hx : x ∈ S ∪ T) :
    ∃ i, ∃ hi : i < (runBlocks S T).length, x ∈ (runBlocks S T)[i]'hi := by
  have hf : x ∈ (runBlocks S T).flatten := by
    rw [splitRuns_flatten]; exact (Finset.mem_sort (· ≤ ·)).mpr hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb; exact ⟨i, hi, hxb⟩

private theorem runBlocks_mem_S_or_T {S T : Finset ℕ} (i : ℕ) (hi : i < (runBlocks S T).length) :
    (∀ x ∈ (runBlocks S T)[i]'hi, x ∈ S) ∨ (∀ x ∈ (runBlocks S T)[i]'hi, x ∈ T) := by
  obtain ⟨c, hc⟩ := (splitRuns_spec _ _).2.2.1 _ (List.getElem_mem hi)
  have hmemU : ∀ x ∈ (runBlocks S T)[i]'hi, x ∈ S ∪ T := fun x hx => by
    have hf : x ∈ (runBlocks S T).flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hx⟩
    rw [splitRuns_flatten] at hf; exact (Finset.mem_sort (· ≤ ·)).mp hf
  cases c with
  | true => exact Or.inl fun x hx => of_decide_eq_true (hc x hx)
  | false =>
    exact Or.inr fun x hx =>
      (Finset.mem_union.mp (hmemU x hx)).resolve_left (by simpa using hc x hx)

private theorem runBlocks_step_S {S T : Finset ℕ} {i : ℕ} (hi : i + 1 < (runBlocks S T).length)
    (hS : ∀ x ∈ (runBlocks S T)[i]'(by omega), x ∈ S) :
    ∀ x ∈ (runBlocks S T)[i + 1]'hi, x ∈ T := by
  rcases runBlocks_mem_S_or_T (i + 1) hi with hS1 | hT1
  · exfalso; have hi0 : i < (runBlocks S T).length := Nat.lt_of_succ_lt hi
    obtain ⟨xi, hxi⟩ := List.exists_mem_of_ne_nil _ (splitRuns_ne_nil _ _ _ (List.getElem_mem hi0))
    obtain ⟨xi1, hxi1⟩ := List.exists_mem_of_ne_nil _ (splitRuns_ne_nil _ _ _ (List.getElem_mem hi))
    have hrel := (List.isChain_iff_getElem.mp (splitRuns_spec _ _).2.2.2.1) i hi xi hxi xi1 hxi1
    simp [hS xi hxi, hS1 xi1 hxi1] at hrel
  · exact hT1

private theorem runBlocks_eq_swap {S T : Finset ℕ} (hdisj : Disjoint S T) :
    runBlocks T S = runBlocks S T := by
  simp only [runBlocks, Finset.union_comm T S]
  have heq : ∀ l : List ℕ, (∀ x ∈ l, x ∈ S ∪ T) →
      splitRuns (fun x => decide (x ∈ T)) l = splitRuns (fun x => decide (x ∈ S)) l := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      have hxU := hl x List.mem_cons_self
      have hxsU : ∀ y ∈ xs, y ∈ S ∪ T := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      simp only [splitRuns]; rw [ih hxsU]
      cases h : splitRuns (fun x => decide (x ∈ S)) xs with
      | nil => rfl
      | cons c cs =>
        cases c with
        | nil => rfl
        | cons y ys =>
          have hyU : y ∈ S ∪ T := hxsU y (by
            have hf := List.mem_flatten.mpr ⟨y :: ys, h ▸ List.mem_cons_self, List.mem_cons_self⟩
            rwa [splitRuns_flatten] at hf)
          have hbool : (decide (x ∈ T) = decide (y ∈ T)) ↔ (decide (x ∈ S) = decide (y ∈ S)) := by
            have h1 : decide (x ∈ T) = !decide (x ∈ S) := by
              rcases Finset.mem_union.mp hxU with h' | h'
              · simp [h', Finset.disjoint_left.mp hdisj h']
              · simp [h', Finset.disjoint_right.mp hdisj h']
            have h2 : decide (y ∈ T) = !decide (y ∈ S) := by
              rcases Finset.mem_union.mp hyU with h' | h'
              · simp [h', Finset.disjoint_left.mp hdisj h']
              · simp [h', Finset.disjoint_right.mp hdisj h']
            rw [h1, h2]; cases decide (x ∈ S) <;> cases decide (y ∈ S) <;> simp
          simp only [consRun, hbool]
  exact heq _ fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx

private theorem mem_runBlocks_swap {S T : Finset ℕ} (hdisj : Disjoint S T) {i j : ℕ}
    (hi : i < (runBlocks T S).length) (hj : j < (runBlocks S T).length) (hij : i = j)
    {x : ℕ} (hx : x ∈ (runBlocks T S)[i]'hi) : x ∈ (runBlocks S T)[j]'hj := by
  subst hij; exact mem_getElem_of_list_eq (runBlocks_eq_swap hdisj) hi hx

private theorem mem_runBlocks_swap_symm {S T : Finset ℕ} (hdisj : Disjoint S T) {i j : ℕ}
    (hi : i < (runBlocks S T).length) (hj : j < (runBlocks T S).length) (hij : i = j)
    {x : ℕ} (hx : x ∈ (runBlocks S T)[i]'hi) : x ∈ (runBlocks T S)[j]'hj :=
  mem_runBlocks_swap hdisj.symm hi hj hij hx

private theorem runBlocks_step_T {S T : Finset ℕ} (hdisj : Disjoint S T)
    {i : ℕ} (hi : i + 1 < (runBlocks S T).length)
    (hT : ∀ x ∈ (runBlocks S T)[i]'(by omega), x ∈ T) :
    ∀ x ∈ (runBlocks S T)[i + 1]'hi, x ∈ S := by
  have hsw := runBlocks_eq_swap hdisj
  have := runBlocks_step_S (i := i) (by rw [hsw]; exact hi)
    (fun x hx => hT x (mem_runBlocks_swap hdisj _ _ rfl hx))
  exact fun x hx => this x (mem_runBlocks_swap_symm hdisj hi _ rfl hx)

private theorem runBlocks_consecutive_gap {S T : Finset ℕ} (hdisj : Disjoint S T)
    {i i1 i2 : ℕ} (hi1 : i1 = i + 1) (hi2 : i2 = i + 2) (hlt2 : i2 < (runBlocks S T).length)
    (hS0 : ∀ x ∈ (runBlocks S T)[i]'(by omega), x ∈ S)
    (hT1 : ∀ x ∈ (runBlocks S T)[i1]'(by omega), x ∈ T)
    (hS2 : ∀ x ∈ (runBlocks S T)[i2]'hlt2, x ∈ S) :
    let u := ((runBlocks S T)[i]'(by omega)).getLast
      (splitRuns_ne_nil _ _ _ (List.getElem_mem (by omega : i < (runBlocks S T).length)))
    let v := ((runBlocks S T)[i2]'hlt2)[0]'(List.length_pos_iff.mpr
      (splitRuns_ne_nil _ _ _ (List.getElem_mem hlt2)))
    u ∈ S ∧ v ∈ S ∧ u < v ∧ (∀ z ∈ S, z ≤ u ∨ v ≤ z) ∧
      ∀ t ∈ (runBlocks S T)[i1]'(by omega), u < t ∧ t < v := by
  subst hi1; subst hi2; intro u v
  have hi0 : i < (runBlocks S T).length := by omega
  have hi1' : i + 1 < (runBlocks S T).length := by omega
  have hne0 := splitRuns_ne_nil _ _ _ (List.getElem_mem hi0)
  have huS : u ∈ S := hS0 u (List.getLast_mem hne0)
  have hvS : v ∈ S := hS2 v (List.getElem_mem _)
  have hlt : ∀ a b, a < b → ∀ (ha : a < (runBlocks S T).length) (hb : b < (runBlocks S T).length),
      ∀ x ∈ (runBlocks S T)[a]'ha, ∀ y ∈ (runBlocks S T)[b]'hb, x < y :=
    fun a b hab ha hb => splitRuns_pairwise_lt ((S ∪ T).sortedLT_sort) ha hb hab
  have huv := hlt i (i + 2) (by omega) hi0 hlt2 u (List.getLast_mem hne0) v (List.getElem_mem _)
  have hmid : ∀ t ∈ (runBlocks S T)[i + 1]'hi1', u < t ∧ t < v := fun t ht =>
    ⟨hlt i (i + 1) (by omega) hi0 hi1' u (List.getLast_mem hne0) t ht,
      hlt (i + 1) (i + 2) (by omega) hi1' hlt2 t ht v (List.getElem_mem _)⟩
  have hconsec : ∀ z ∈ S, z ≤ u ∨ v ≤ z := by
    intro z hzS; obtain ⟨j, hj, hzb⟩ := mem_runBlocks_of_mem (Finset.mem_union_left T hzS)
    have hpf := (List.pairwise_flatten.mp (by
      rw [splitRuns_flatten (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·))]
      exact ((S ∪ T).sortedLT_sort).pairwise)).1
    rcases lt_trichotomy j (i + 1) with hj_lt | rfl | hj_gt
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj_lt' | rfl
      · exact Or.inl (le_of_lt (hlt j i hj_lt' hj hi0 z hzb u (List.getLast_mem hne0)))
      · exact Or.inl (((hpf _ (List.getElem_mem hi0)).imp le_of_lt).rel_getLast hzb)
    · exfalso; exact Finset.disjoint_left.mp hdisj hzS (hT1 z hzb)
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj_gt) with hj_gt' | rfl
      · exact Or.inr (le_of_lt (hlt (i + 2) j hj_gt' hlt2 hj v (List.getElem_mem _) z hzb))
      · have hr := ((hpf _ (List.getElem_mem hlt2)).imp le_of_lt).rel_head hzb
        rw [List.head_eq_getElem] at hr; exact Or.inr hr
  exact ⟨huS, hvS, huv, hconsec, hmid⟩

private theorem getElem_zero_flatten_zero {l : List (List ℕ)} (hl : 0 < l.length)
    (hl0 : l[0]'hl ≠ []) :
    (l[0]'hl)[0]'(List.length_pos_iff.mpr hl0) = l.flatten[0]'(by
      cases l with
      | nil => simp at hl
      | cons b _ =>
        cases b with
        | nil => simp at hl0
        | cons _ _ => simp) := by
  cases l with
  | nil => simp at hl
  | cons b _ =>
    cases b with
    | nil => simp at hl0
    | cons _ _ => simp

private theorem runBlocks_first_min {S T : Finset ℕ} (hdisj : Disjoint S T)
    (hS : S.Nonempty) (hT : T.Nonempty) (hpos : 0 < (runBlocks S T).length)
    (h0S : ∀ x ∈ (runBlocks S T)[0]'hpos, x ∈ S) :
    ((runBlocks S T)[0]'hpos)[0]'(List.length_pos_iff.mpr
      (splitRuns_ne_nil _ _ _ (List.getElem_mem hpos))) = S.min' hS ∧ S.min' hS < T.min' hT := by
  have hne0 := splitRuns_ne_nil _ _ _ (List.getElem_mem hpos)
  have hhead : ((runBlocks S T)[0]'hpos)[0]'(List.length_pos_iff.mpr hne0) =
      (S ∪ T).min' (hS.mono Finset.subset_union_left) := by
    have h0 := getElem_zero_flatten_zero hpos hne0
    have hflat : (runBlocks S T).flatten = (S ∪ T).sort (· ≤ ·) := splitRuns_flatten _ _
    rw [h0, getElem_eq_of_list_eq hflat, Finset.min'_eq_sorted_zero]
  have hU_min : (S ∪ T).min' (hS.mono Finset.subset_union_left) = S.min' hS :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_union_left T (Finset.min'_mem S hS)))
      (Finset.min'_le S _ (hhead ▸ h0S _ (List.getElem_mem _)))
  have hle := Finset.min'_le _ _ (Finset.mem_union_right S (Finset.min'_mem T hT))
  rw [hU_min] at hle
  exact ⟨hhead.trans hU_min, lt_of_le_of_ne hle fun heq =>
    Finset.disjoint_left.mp hdisj (Finset.min'_mem S hS) (heq ▸ Finset.min'_mem T hT)⟩

private theorem runBlocks_snd_min {S T : Finset ℕ} (hdisj : Disjoint S T)
    (hT : T.Nonempty) (h2 : 2 ≤ (runBlocks S T).length)
    (h0S : ∀ x ∈ (runBlocks S T)[0]'(by omega), x ∈ S)
    (h1T : ∀ x ∈ (runBlocks S T)[1]'(by omega), x ∈ T) :
    ((runBlocks S T)[1]'(by omega))[0]'(List.length_pos_iff.mpr
      (splitRuns_ne_nil _ _ _ (List.getElem_mem (by omega : 1 < (runBlocks S T).length)))) =
      T.min' hT := by
  have h1lt : 1 < (runBlocks S T).length := by omega
  have hne1 := splitRuns_ne_nil _ _ _ (List.getElem_mem h1lt)
  apply le_antisymm _ (Finset.min'_le T _ (h1T _ (List.getElem_mem _)))
  refine Finset.le_min' T hT _ fun t ht => ?_
  obtain ⟨j, hj, htb⟩ := mem_runBlocks_of_mem (Finset.mem_union_right S ht)
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact absurd ht (Finset.disjoint_left.mp hdisj (h0S t htb))
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_pos) with hj1 | hj_gt
    · have hpf := (List.pairwise_flatten.mp (by
        rw [splitRuns_flatten (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·))]
        exact ((S ∪ T).sortedLT_sort).pairwise)).1
      have hr := (hpf _ (List.getElem_mem h1lt)).imp le_of_lt
      have hr' := hr.rel_head (getElem_eq_of_eq hj h1lt hj1.symm ▸ htb)
      rw [List.head_eq_getElem] at hr'; exact hr'
    · exact le_of_lt (splitRuns_pairwise_lt ((S ∪ T).sortedLT_sort) h1lt hj hj_gt _
        (List.getElem_mem _) t htb)

private theorem runBlocks_last_max {S T : Finset ℕ} (hdisj : Disjoint S T)
    (hS : S.Nonempty) (hT : T.Nonempty) (hpos : 0 < (runBlocks S T).length)
    (hlS : ∀ x ∈ (runBlocks S T)[(runBlocks S T).length - 1]'(Nat.sub_lt hpos zero_lt_one),
      x ∈ S) :
    ((runBlocks S T)[(runBlocks S T).length - 1]'(Nat.sub_lt hpos zero_lt_one)).getLast
        (splitRuns_ne_nil _ _ _ (List.getElem_mem (Nat.sub_lt hpos zero_lt_one))) =
      S.max' hS ∧ T.max' hT < S.max' hS := by
  have hlast_lt : (runBlocks S T).length - 1 < (runBlocks S T).length := Nat.sub_lt hpos zero_lt_one
  have hneL := splitRuns_ne_nil _ _ _ (List.getElem_mem hlast_lt)
  have hlast_mem := hlS _ (List.getLast_mem hneL)
  have hlast_eq : ((runBlocks S T)[(runBlocks S T).length - 1]'hlast_lt).getLast hneL =
      (S ∪ T).max' (hS.mono Finset.subset_union_left) := by
    apply le_antisymm (Finset.le_max' _ _ (Finset.mem_union_left T hlast_mem))
    obtain ⟨j, hj, hmb⟩ :=
      mem_runBlocks_of_mem (Finset.max'_mem (S ∪ T) (hS.mono Finset.subset_union_left))
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hj_lt | hj_eq
    · exact le_of_lt (splitRuns_pairwise_lt ((S ∪ T).sortedLT_sort) hj hlast_lt hj_lt _ hmb _
        (List.getLast_mem hneL))
    · have hpf := (List.pairwise_flatten.mp (by
        rw [splitRuns_flatten (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·))]
        exact ((S ∪ T).sortedLT_sort).pairwise)).1 _ (List.getElem_mem hlast_lt)
      rw [getElem_eq_of_eq hj hlast_lt hj_eq] at hmb; exact (hpf.imp le_of_lt).rel_getLast hmb
  have hS_max : (S ∪ T).max' (hS.mono Finset.subset_union_left) = S.max' hS :=
    le_antisymm (Finset.le_max' S _ (hlast_eq ▸ hlast_mem))
      (Finset.le_max' _ _ (Finset.mem_union_left T (Finset.max'_mem S hS)))
  have hle := Finset.le_max' _ _ (Finset.mem_union_right S (Finset.max'_mem T hT))
  rw [hS_max] at hle
  exact ⟨hlast_eq.trans hS_max, lt_of_le_of_ne hle fun heq =>
    Finset.disjoint_left.mp hdisj (Finset.max'_mem S hS) (heq ▸ Finset.max'_mem T hT)⟩

private theorem runBlocks_pos {S T : Finset ℕ} (hS : S.Nonempty) :
    0 < (runBlocks S T).length := by
  by_contra h0
  have hflat : (runBlocks S T).flatten = [] := by
    rw [List.length_eq_zero_iff.mp (by omega : (runBlocks S T).length = 0)]; rfl
  rw [splitRuns_flatten] at hflat
  have hmem : S.min' hS ∈ (S ∪ T).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left T (Finset.min'_mem S hS))
  rw [hflat] at hmem; simp at hmem

private theorem runCount_ge_three_of_overlap {S T : Finset ℕ} (hdisj : Disjoint S T)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : S.min' hS ≤ T.max' hT) (hTS : T.min' hT ≤ S.max' hS) :
    3 ≤ runCount S T := by
  rw [← runBlocks_length_eq]; have h0 := runBlocks_pos (T := T) hS; by_contra hlt3
  have hle2 : (runBlocks S T).length ≤ 2 := by omega
  wlog h0S : ∀ x ∈ (runBlocks S T)[0]'h0, x ∈ S
  · rcases runBlocks_mem_S_or_T 0 h0 with h | h0T
    · exact absurd h h0S
    · exact this hdisj.symm hT hS hTS hST
        (by rw [runBlocks_eq_swap hdisj]; exact h0) (by rw [runBlocks_eq_swap hdisj]; exact hlt3)
        (by rw [runBlocks_eq_swap hdisj]; exact hle2)
        (fun x hx => h0T x (mem_runBlocks_swap hdisj _ h0 rfl hx))
  rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
  · obtain ⟨j, hj, hmem⟩ := mem_runBlocks_of_mem (Finset.mem_union_right S (Finset.min'_mem T hT))
    exact Finset.disjoint_left.mp hdisj
      (h0S _ (getElem_eq_of_eq hj h0 (by omega) ▸ hmem)) (Finset.min'_mem T hT)
  · have h1T := runBlocks_step_S (by omega) h0S
    obtain ⟨j, hj, hmem⟩ := mem_runBlocks_of_mem (Finset.mem_union_left T (Finset.max'_mem S hS))
    have hj0 : j = 0 := (by omega : j = 0 ∨ j = 1).elim id fun h => by
      subst h; exact absurd (h1T _ hmem) (Finset.disjoint_left.mp hdisj (Finset.max'_mem S hS))
    obtain ⟨j', hj', hmem'⟩ :=
      mem_runBlocks_of_mem (Finset.mem_union_right S (Finset.min'_mem T hT))
    have hj1 : j' = 1 := (by omega : j' = 0 ∨ j' = 1).elim (fun h => by
      subst h
      exact absurd (h0S _ hmem') (Finset.disjoint_right.mp hdisj (Finset.min'_mem T hT))) id
    have := splitRuns_pairwise_lt ((S ∪ T).sortedLT_sort) hj hj' (by omega) _ hmem _ hmem'; omega

private theorem sep_symm {δ : ℕ} {S T : Finset ℕ}
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) :
    ∀ t ∈ T, ∀ s ∈ S, δ ≤ Int.natAbs ((t : ℤ) - (s : ℤ)) := fun t ht s hs => by
  have := hsep s hs t ht; omega

private theorem sep_lt_or_gt {δ : ℕ} {S T : Finset ℕ}
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ)))
    {s t : ℕ} (hs : s ∈ S) (ht : t ∈ T) : s + δ ≤ t ∨ t + δ ≤ s := by
  have := hsep s hs t ht; omega

private theorem sep_disjoint {δ : ℕ} {S T : Finset ℕ} (hδ : 1 ≤ δ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) : Disjoint S T :=
  Finset.disjoint_left.mpr fun x hxS hxT => by have := hsep x hxS x hxT; omega

private theorem confinement_of_runCount_eq_three_S_outer {δ : ℕ} {S T : Finset ℕ}
    (hT : T.Nonempty) (hδ : 1 ≤ δ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (h3 : (runBlocks S T).length = 3) (h0S : ∀ x ∈ (runBlocks S T)[0]'(by rw [h3]; omega), x ∈ S) :
    ∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧ (∀ z ∈ S, z ≤ x ∨ y ≤ z) ∧
      x + δ ≤ T.min' hT ∧ T.max' hT + δ ≤ y := by
  have hdisj := sep_disjoint hδ hsep
  have h1T := runBlocks_step_S (by rw [h3]; omega) h0S
  have h2S := runBlocks_step_T hdisj (by rw [h3]; omega) h1T
  obtain ⟨huS, hvS, huv, hconsec, hmid⟩ :=
    runBlocks_consecutive_gap hdisj rfl rfl (by rw [h3]; omega) h0S h1T h2S
  have hT_sub : ∀ t ∈ T, t ∈ (runBlocks S T)[1]'(by rw [h3]; omega) := fun t ht => by
    obtain ⟨j, hj, htb⟩ := mem_runBlocks_of_mem (Finset.mem_union_right S ht)
    rcases (by rw [h3] at hj; omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact absurd ht (Finset.disjoint_left.mp hdisj (h0S t htb))
    · exact htb
    · exact absurd ht (Finset.disjoint_left.mp hdisj (h2S t htb))
  have := hmid (T.min' hT) (hT_sub _ (Finset.min'_mem T hT))
  have := hmid (T.max' hT) (hT_sub _ (Finset.max'_mem T hT))
  have := sep_lt_or_gt hsep huS (Finset.min'_mem T hT)
  have := sep_lt_or_gt hsep hvS (Finset.max'_mem T hT)
  refine ⟨_, _, huS, hvS, huv, hconsec, ?_, ?_⟩ <;> omega

private theorem confinement_of_runCount_eq_three {δ : ℕ} {S T : Finset ℕ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hδ : 1 ≤ δ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (h3 : runCount S T = 3) :
    (∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧ (∀ z ∈ S, z ≤ x ∨ y ≤ z) ∧
        x + δ ≤ T.min' hT ∧ T.max' hT + δ ≤ y) ∨
      (∃ x y, x ∈ T ∧ y ∈ T ∧ x < y ∧ (∀ z ∈ T, z ≤ x ∨ y ≤ z) ∧
        x + δ ≤ S.min' hS ∧ S.max' hS + δ ≤ y) := by
  have hdisj := sep_disjoint hδ hsep
  have hlen : (runBlocks S T).length = 3 := by rw [runBlocks_length_eq]; exact h3
  rcases runBlocks_mem_S_or_T 0 (by rw [hlen]; omega) with h0S | h0T
  · exact Or.inl (confinement_of_runCount_eq_three_S_outer hT hδ hsep hlen h0S)
  · have hlen' : (runBlocks T S).length = 3 := by rw [runBlocks_eq_swap hdisj]; exact hlen
    exact Or.inr (confinement_of_runCount_eq_three_S_outer hS hδ (sep_symm hsep) hlen'
      (fun x hx => h0T x (mem_runBlocks_swap hdisj _ (by rw [hlen]; omega) rfl hx)))

/-! ### Five runs, four runs, quantitative confinement, and remark witnesses -/

private theorem five_runs_arith (α β γ : ℕ) (h2β : (α - 1) * (γ - 1) + 4 ≤ 2 * β)
    (hα : β ≤ 2 * α - 3) (hγ : β ≤ 2 * γ - 3) : False := by
  rcases le_or_gt α 1 with _ | _
  · have : 2 * α - 3 = 0 := by omega
    omega
  rcases le_or_gt γ 1 with _ | _
  · have : 2 * γ - 3 = 0 := by omega
    omega
  rcases le_total α γ with hαγ | hγα
  · have hsq : (α - 1) * (α - 1) ≤ (α - 1) * (γ - 1) :=
      Nat.mul_le_mul_left (α - 1) (Nat.sub_le_sub_right hαγ 1)
    obtain ⟨α', rfl⟩ : ∃ α', α = α' + 2 := ⟨α - 2, by omega⟩
    rw [show α' + 2 - 1 = α' + 1 from by omega] at hsq h2β
    have hα' : β ≤ 2 * α' + 1 := by omega
    have h2β' : (α' + 1) * (α' + 1) + 4 ≤ 2 * β := le_trans (Nat.add_le_add_right hsq 4) h2β
    zify at hα' h2β'; nlinarith [sq_nonneg ((α' : ℤ) - 1)]
  · have hsq : (γ - 1) * (γ - 1) ≤ (α - 1) * (γ - 1) :=
      Nat.mul_le_mul_right (γ - 1) (Nat.sub_le_sub_right hγα 1)
    obtain ⟨γ', rfl⟩ : ∃ γ', γ = γ' + 2 := ⟨γ - 2, by omega⟩
    rw [show γ' + 2 - 1 = γ' + 1 from by omega] at hsq h2β
    have hγ' : β ≤ 2 * γ' + 1 := by omega
    have h2β' : (γ' + 1) * (γ' + 1) + 4 ≤ 2 * β := le_trans (Nat.add_le_add_right hsq 4) h2β
    zify at hγ' h2β'; nlinarith [sq_nonneg ((γ' : ℤ) - 1)]

private theorem gap_of_alt_runs {N δ : ℕ} {S T : Finset ℕ} (hS : IsEvenGapSeq N S)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (hδ : 1 ≤ δ)
    (i i1 i2 : ℕ) (hi1 : i1 = i + 1) (hi2 : i2 = i + 2) (hlt2 : i2 < (runBlocks S T).length)
    (hS0 : ∀ x ∈ (runBlocks S T)[i]'(by omega), x ∈ S)
    (hT1 : ∀ x ∈ (runBlocks S T)[i1]'(by omega), x ∈ T)
    (hS2 : ∀ x ∈ (runBlocks S T)[i2]'hlt2, x ∈ S) :
    let u := ((runBlocks S T)[i]'(by omega)).getLast
      (splitRuns_ne_nil _ _ _ (List.getElem_mem (by omega : i < (runBlocks S T).length)))
    let v := ((runBlocks S T)[i2]'hlt2)[0]'(List.length_pos_iff.mpr
      (splitRuns_ne_nil _ _ _ (List.getElem_mem hlt2)))
    ∃ k, ∃ hk : k + 1 < (S.sort (· ≤ ·)).length, ∃ hk_w : k + 1 < (orderedWeights N S).length,
      ∃ hk_g : k < (gapHalfLengths S).length,
      (S.sort (· ≤ ·))[k]'(by omega) = u ∧ (S.sort (· ≤ ·))[k + 1]'hk = v ∧
      (orderedWeights N S)[k + 1]'hk_w = (gapHalfLengths S)[k]'hk_g ∧
      v = u + 2 * (gapHalfLengths S)[k]'hk_g ∧ 0 < (gapHalfLengths S)[k]'hk_g ∧
      (∀ t ∈ (runBlocks S T)[i1]'(by omega), u + δ ≤ t ∧ t + δ ≤ v) := by
  subst hi1; subst hi2; intro u v; have hdisj := sep_disjoint hδ hsep
  obtain ⟨huS, hvS, huv, hc, hmid⟩ := runBlocks_consecutive_gap hdisj rfl rfl hlt2 hS0 hT1 hS2
  obtain ⟨k, hk, hku, hkv, hv_eq⟩ := hS.exists_halfLength_of_consecutive huS hvS huv hc
  have hk_g : k < (gapHalfLengths S).length := by
    rw [gapHalfLengths_length, ← Finset.length_sort (s := S) (r := (· ≤ ·))]; omega
  have hk_w : k + 1 < (orderedWeights N S).length := by
    rw [orderedWeights_length hS.nonempty, ← Finset.length_sort (s := S) (r := (· ≤ ·))]; omega
  refine ⟨k, hk, hk_w, hk_g, hku, hkv, orderedWeights_getElem_succ hS.nonempty hk_g, hv_eq,
    hS.one_le_gapHalfLengths (List.getElem_mem hk_g), fun t ht => ?_⟩
  have hm := hmid t ht; have htT := hT1 t ht
  have := sep_lt_or_gt hsep huS htT; have := sep_lt_or_gt hsep hvS htT; omega

private theorem five_runs_contradiction {N : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 2 ≤ Int.natAbs ((s : ℤ) - (t : ℤ)))
    (hlen5 : 5 ≤ (runBlocks S T).length)
    (h0S : ∀ x ∈ (runBlocks S T)[0]'(by omega), x ∈ S) : False := by
  have hdisj := sep_disjoint (by omega : 1 ≤ 2) hsep
  have h1T := runBlocks_step_S (by omega) h0S; have h2S := runBlocks_step_T hdisj (by omega) h1T
  have h3T := runBlocks_step_S (by omega) h2S; have h4S := runBlocks_step_T hdisj (by omega) h3T
  obtain ⟨a, ha, ha_w, ha_g, hau1, hav1, ha_ow, hv1_eq, hα_pos, hmid1⟩ :=
    gap_of_alt_runs hS.1 hsep (by omega) 0 1 2 rfl rfl (by omega) h0S h1T h2S
  obtain ⟨b, hb, hb_w, hb_g, hbu2, hbv2, hb_ow, hv2_eq, hγ_pos, hmid2⟩ :=
    gap_of_alt_runs hS.1 hsep (by omega) 2 3 4 rfl rfl (by omega) h2S h3T h4S
  let u₁ := ((runBlocks S T)[0]'(by omega)).getLast (splitRuns_ne_nil _ _ _ (List.getElem_mem _))
  let v₁ := ((runBlocks S T)[2]'(by omega))[0]'(List.length_pos_iff.mpr
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _)))
  let u₂ := ((runBlocks S T)[2]'(by omega)).getLast (splitRuns_ne_nil _ _ _ (List.getElem_mem _))
  let v₂ := ((runBlocks S T)[4]'(by omega))[0]'(List.length_pos_iff.mpr
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _)))
  let α := (gapHalfLengths S)[a]'ha_g; let γ := (gapHalfLengths S)[b]'hb_g
  have hpf_sort := (List.pairwise_flatten.mp (by
    rw [splitRuns_flatten (fun x => decide (x ∈ S)) ((S ∪ T).sort (· ≤ ·))]
    exact ((S ∪ T).sortedLT_sort).pairwise)).1
  have hv1_le_u2 : v₁ ≤ u₂ :=
    ((hpf_sort _ (List.getElem_mem
        (by omega : 2 < (runBlocks S T).length))).imp le_of_lt).rel_getLast
      (List.getElem_mem (List.length_pos_iff.mpr (splitRuns_ne_nil _ _ _ (List.getElem_mem _))))
  have ha_le_b : a + 1 ≤ b := by
    by_contra! hba; have hlt := sort_getElem_lt (by omega : b < (S.sort (· ≤ ·)).length) ha hba
    dsimp only [v₁, u₂] at hv1_le_u2; rw [hbu2, hav1] at hlt; omega
  have hS_sec : (α - 1) * (γ - 1) ≤ u₂ - v₁ := by
    have hs := hS.2 ⟨a + 1, ha_w⟩ ⟨b + 1, hb_w⟩ (by simp; omega)
      (by simpa [Fin.getElem_fin, ha_ow] using hα_pos)
      (by simpa [Fin.getElem_fin, hb_ow] using hγ_pos)
    simp only [Fin.getElem_fin, ha_ow, hb_ow] at hs
    have hspan := two_mul_interveningWeight_eq hS.1 (a := a + 1) (b := b + 1) (by omega) hb_w
    rw [(getElem_eq_of_eq _ (by omega) (by omega : b + 1 - 1 = b)).trans hbu2, hav1] at hspan
    exact le_trans hs (le_of_eq hspan)
  have hsw := runBlocks_eq_swap hdisj
  obtain ⟨c, hc, hc_w, hc_g, hcz, hcw, hc_ow, hw_eq, hβ_pos, hmidT⟩ :=
    gap_of_alt_runs hT.1 (sep_symm hsep) (by omega) 1 2 3 rfl rfl (by rw [hsw]; omega)
      (fun x hx => h1T x (mem_runBlocks_swap hdisj _ _ rfl hx))
      (fun x hx => h2S x (mem_runBlocks_swap hdisj _ _ rfl hx))
      (fun x hx => h3T x (mem_runBlocks_swap hdisj _ _ rfl hx))
  let z := ((runBlocks T S)[1]'(by rw [hsw]; omega)).getLast
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _))
  let w := ((runBlocks T S)[3]'(by rw [hsw]; omega))[0]'(List.length_pos_iff.mpr
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _)))
  let β := (gapHalfLengths T)[c]'hc_g
  have hz_eq : z = ((runBlocks S T)[1]'(by omega)).getLast
      (splitRuns_ne_nil _ _ _ (List.getElem_mem _)) := by
    dsimp only [z]; simp only [getElem_eq_of_list_eq hsw]
  have hw_eq' : w = ((runBlocks S T)[3]'(by omega))[0]'(List.length_pos_iff.mpr
      (splitRuns_ne_nil _ _ _ (List.getElem_mem _))) := by
    dsimp only [w]; simp only [getElem_eq_of_list_eq hsw]
  have hz_v1 := (hmidT v₁
    (mem_runBlocks_swap_symm hdisj (by omega) (by rw [hsw]; omega) rfl (List.getElem_mem _))).1
  have hu2_w := (hmidT u₂ (mem_runBlocks_swap_symm hdisj (by omega) (by rw [hsw]; omega) rfl
    (List.getLast_mem (splitRuns_ne_nil _ _ _ (List.getElem_mem _))))).2
  have h2β_lower : (α - 1) * (γ - 1) + 4 ≤ 2 * β := by dsimp only [v₁, u₂, β] at *; omega
  have hne1 := splitRuns_ne_nil _ _ _ (List.getElem_mem (by omega : 1 < (runBlocks S T).length))
  let t₀ := ((runBlocks S T)[1]'(by omega))[0]'(List.length_pos_iff.mpr hne1)
  have ht0_min : t₀ = T.min' hT.nonempty := runBlocks_snd_min hdisj hT.nonempty (by omega) h0S h1T
  have hu1_t0 := (hmid1 t₀ (List.getElem_mem _)).1
  have hz_v1' := (hmid1 z (hz_eq ▸ List.getLast_mem hne1)).2
  have hp_ge : 2 ≤ (orderedWeights N T)[0]'(by rw [orderedWeights_length hT.nonempty]; omega) := by
    rw [orderedWeights_getElem_zero hT.nonempty, leftWeight_of_nonempty hT.nonempty, ← ht0_min]
    dsimp only [t₀, u₁] at hu1_t0; omega
  have hβ_upper_α : β ≤ 2 * α - 3 := by
    have hs := hT.2 ⟨0, by rw [orderedWeights_length hT.nonempty]; omega⟩ ⟨c + 1, hc_w⟩
      (by simp) (by simp only [Fin.getElem_fin]; omega)
      (by simpa [Fin.getElem_fin, hc_ow] using hβ_pos)
    simp only [Fin.getElem_fin, hc_ow] at hs
    have hspan := two_mul_interveningWeight_eq hT.1 (a := 0) (b := c + 1) (by omega) hc_w
    have h0_eq : (T.sort (· ≤ ·))[0]'(by
        rw [Finset.length_sort]; exact Finset.card_pos.mpr hT.nonempty) = t₀ := by
      rw [← Finset.min'_eq_sorted_zero, ht0_min]
    rw [h0_eq, (getElem_eq_of_eq _ (by omega) (by omega : c + 1 - 1 = c)).trans hcz] at hspan
    have hmul : β - 1 ≤
        ((orderedWeights N T)[0]'(by rw [orderedWeights_length hT.nonempty]; omega) - 1) *
          ((gapHalfLengths T)[c]'hc_g - 1) := by
      simpa only [β] using Nat.le_mul_of_pos_left (β - 1) (by omega)
    have hle : z - t₀ ≤ 2 * α - 4 := by dsimp only [z, u₁, v₁, α] at *; omega
    have := le_trans hmul (le_trans hs (hspan ▸ hle)); dsimp only [β] at *; omega
  have hne3 := splitRuns_ne_nil _ _ _ (List.getElem_mem (by omega : 3 < (runBlocks S T).length))
  let t₁ := ((runBlocks S T)[3]'(by omega)).getLast hne3
  have ht1T := h3T t₁ (List.getLast_mem hne3)
  obtain ⟨n, hn, hnt1⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr ht1T)
  have hc1_le_n : c + 1 ≤ n := by
    by_contra! hnc; have hlt := sort_getElem_lt (S := T) hn hc hnc
    have := ((hpf_sort _ (List.getElem_mem (by omega : 3 < (runBlocks S T).length))).imp
        le_of_lt).rel_getLast
      (List.getElem_mem (List.length_pos_iff.mpr hne3))
    rw [hnt1, hcw] at hlt; dsimp only [t₁] at hlt; omega
  have hn1_lt_w : n + 1 < (orderedWeights N T).length := by
    rw [orderedWeights_length hT.nonempty, ← Finset.length_sort (s := T) (r := (· ≤ ·))]; omega
  have hTlen_s : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort (· ≤ ·)
  have hq_ge : 2 ≤ (orderedWeights N T)[n + 1]'hn1_lt_w := by
    have ht1_v2 := (hmid2 t₁ (List.getLast_mem hne3)).2
    have hv2S : v₂ ∈ S := h4S v₂ (List.getElem_mem _)
    have hv2_N := hS.1.le_bound hv2S
    rw [Finset.length_sort] at hn
    rcases lt_or_eq_of_le (by omega : n + 1 ≤ T.card) with hn1_lt | hn1_eq
    · have hg : n < (gapHalfLengths T).length := by rw [gapHalfLengths_length]; omega
      rw [orderedWeights_getElem_succ hT.nonempty hg, gapHalfLengths_getElem hg]
      have hn1_mem :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by rw [hTlen_s]; exact hn1_lt))
      obtain ⟨j, hj, hmem_next⟩ := mem_runBlocks_of_mem (Finset.mem_union_right S hn1_mem)
      have hj_gt3 : 3 < j := by
        by_contra! hj3; rcases lt_or_eq_of_le hj3 with hj_lt3 | rfl
        · have := splitRuns_pairwise_lt ((S ∪ T).sortedLT_sort) hj
            (by omega : 3 < (runBlocks S T).length) hj_lt3 _ hmem_next t₁ (List.getLast_mem hne3)
          have := sort_getElem_lt (S := T) (by rw [hTlen_s]; omega)
            (by rw [hTlen_s]; exact hn1_lt) (by omega : n < n + 1)
          rw [hnt1] at this; omega
        · have hrel := ((hpf_sort _ (List.getElem_mem
              (by omega : 3 < (runBlocks S T).length))).imp le_of_lt).rel_getLast hmem_next
          have hrel' : (T.sort (· ≤ ·))[n + 1]'(by rw [hTlen_s]; exact hn1_lt) ≤ t₁ := hrel
          have := sort_getElem_lt (S := T) (by rw [hTlen_s]; omega)
            (by rw [hTlen_s]; exact hn1_lt) (by omega : n < n + 1)
          rw [hnt1] at this; omega
      have hj_ge5 : 5 ≤ j := (by omega : j = 4 ∨ 5 ≤ j).elim
        (fun h => absurd hn1_mem
          (Finset.disjoint_left.mp hdisj (h4S _ (getElem_eq_of_eq hj (by omega) h ▸ hmem_next))))
        id
      have hv2_lt := splitRuns_pairwise_lt ((S ∪ T).sortedLT_sort)
        (by omega : 4 < (runBlocks S T).length) hj (by omega) v₂ (List.getElem_mem _) _ hmem_next
      have hv2_lt' : v₂ < (T.sort (· ≤ ·))[n + 1]'(by rw [hTlen_s]; exact hn1_lt) := hv2_lt
      rcases sep_lt_or_gt hsep hv2S hn1_mem with h | h
      · rw [show (T.sort (· ≤ ·))[n]'(by rw [hTlen_s]; omega) = t₁ from hnt1]
        have hlt_n1 : v₂ + 2 ≤ (T.sort (· ≤ ·))[n + 1]'(by rw [hTlen_s]; exact hn1_lt) := by
          dsimp only [v₂] at hv2_lt'; omega
        dsimp only [t₁, v₂] at ht1_v2 hlt_n1 ⊢; omega
      · dsimp only [v₂] at hv2_lt'; omega
    · have hmax_eq : T.max' hT.nonempty = t₁ := by
        rw [Finset.max'_eq_sorted_last]
        exact (getElem_eq_of_eq (by rw [hTlen_s]; omega) (by rw [hTlen_s]; omega)
          (by rw [hTlen_s]; omega)).trans hnt1
      rw [getElem_eq_of_eq hn1_lt_w (by rw [orderedWeights_length hT.nonempty]; omega)
          (by omega : n + 1 = T.card),
        orderedWeights_getElem_last hT.nonempty, rightWeight_of_nonempty hT.nonempty, hmax_eq]
      dsimp only [t₁, v₂] at ht1_v2 ⊢; omega
  have hu2_w' := (hmid2 w (hw_eq' ▸ List.getElem_mem _)).1
  have ht1_v2' := (hmid2 t₁ (List.getLast_mem hne3)).2
  have hβ_upper_γ : β ≤ 2 * γ - 3 := by
    have hs := hT.2 ⟨c + 1, hc_w⟩ ⟨n + 1, hn1_lt_w⟩ (by simp; omega)
      (by simpa [Fin.getElem_fin, hc_ow] using hβ_pos)
      (by simp only [Fin.getElem_fin]; omega)
    simp only [Fin.getElem_fin, hc_ow] at hs
    have hspan := two_mul_interveningWeight_eq hT.1 (a := c + 1) (b := n + 1) (by omega) hn1_lt_w
    rw [(getElem_eq_of_eq _ (by rw [hTlen_s]; omega) (by omega : n + 1 - 1 = n)).trans hnt1,
      hcw] at hspan
    have hmul : β - 1 ≤
        ((gapHalfLengths T)[c]'hc_g - 1) * ((orderedWeights N T)[n + 1]'hn1_lt_w - 1) := by
      simpa only [β] using Nat.le_mul_of_pos_right (β - 1) (by omega)
    have hle : t₁ - w ≤ 2 * γ - 4 := by dsimp only [w, u₂, v₂, γ] at *; omega
    have := le_trans hmul (le_trans hs (hspan ▸ hle)); dsimp only [β] at *; omega
  exact five_runs_arith α β γ h2β_lower hβ_upper_α hβ_upper_γ

/-- Five-runs lemma: two separated (`δ ≥ 2`) sector-filled sequences have at most four runs. -/
theorem runCount_le_four {N : ℕ} {S T : Finset ℕ} (hS : IsSectorFilled N S)
    (hT : IsSectorFilled N T) (hsep : ∀ s ∈ S, ∀ t ∈ T, 2 ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) :
    runCount S T ≤ 4 := by
  by_contra! h5; have hdisj := sep_disjoint (by omega : 1 ≤ 2) hsep
  have hlen : 5 ≤ (runBlocks S T).length := by rw [runBlocks_length_eq]; omega
  have hpos : 0 < (runBlocks S T).length := by omega
  rcases runBlocks_mem_S_or_T 0 hpos with h0S | h0T
  · exact five_runs_contradiction hS hT hsep hlen h0S
  · have hsw := runBlocks_eq_swap hdisj
    exact five_runs_contradiction hT hS (sep_symm hsep) (by rw [hsw]; exact hlen)
      (fun x hx => h0T x (mem_runBlocks_swap hdisj _ _ rfl hx))

/-- Nested ranges corollary: if `min S < min T ≤ max T < max S`, `T` lies in one gap of `S`. -/
theorem confinement_of_nested_of_isSectorFilled {N δ : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (hδ : 2 ≤ δ)
    (hmin : S.min' hS.nonempty < T.min' hT.nonempty)
    (hmax : T.max' hT.nonempty < S.max' hS.nonempty) :
    ∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧ (∀ z ∈ S, z ≤ x ∨ y ≤ z) ∧
      x + δ ≤ T.min' hT.nonempty ∧ T.max' hT.nonempty + δ ≤ y := by
  have hsep2 : ∀ s ∈ S, ∀ t ∈ T, 2 ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) :=
    fun s hs t ht => le_trans hδ (hsep s hs t ht)
  have hdisj := sep_disjoint (by omega : 1 ≤ δ) hsep
  have hle4 := runCount_le_four hS hT hsep2; have hTmm := Finset.min'_le_max' T hT.nonempty
  have hge3 := runCount_ge_three_of_overlap hdisj hS.nonempty hT.nonempty (by omega) (by omega)
  have hlen_eq := runBlocks_length_eq S T
  have hpos : 0 < (runBlocks S T).length := by rw [hlen_eq]; omega
  have h0S : ∀ x ∈ (runBlocks S T)[0]'hpos, x ∈ S := by
    rcases runBlocks_mem_S_or_T 0 hpos with h0S | h0T
    · exact h0S
    · exfalso; have hsw := runBlocks_eq_swap hdisj
      have hf := (runBlocks_first_min hdisj.symm hT.nonempty hS.nonempty (by rw [hsw]; exact hpos)
        (fun x hx => h0T x (mem_runBlocks_swap hdisj _ hpos rfl hx))).2; omega
  have hlastS : ∀ x ∈ (runBlocks S T)[(runBlocks S T).length - 1]'(Nat.sub_lt hpos zero_lt_one),
      x ∈ S := by
    rcases runBlocks_mem_S_or_T ((runBlocks S T).length - 1) (Nat.sub_lt hpos zero_lt_one) with
        hlS | hlT
    · exact hlS
    · exfalso; have hsw := runBlocks_eq_swap hdisj
      have hpos' : 0 < (runBlocks T S).length := by rw [hsw]; exact hpos
      have hl := (runBlocks_last_max hdisj.symm hT.nonempty hS.nonempty hpos'
        (fun x hx => hlT x
          (mem_runBlocks_swap hdisj _ (Nat.sub_lt hpos zero_lt_one) (by rw [hsw]) hx))).2
      omega
  have hne4 : (runBlocks S T).length ≠ 4 := by
    intro h4; have h1T := runBlocks_step_S (by rw [h4]; omega) h0S
    have h2S := runBlocks_step_T hdisj (by rw [h4]; omega) h1T
    have h3T := runBlocks_step_S (by rw [h4]; omega) h2S
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
      (splitRuns_ne_nil _ _ _ (List.getElem_mem (by rw [h4]; omega : 3 < (runBlocks S T).length)))
    exact Finset.disjoint_left.mp hdisj
      (hlastS x (getElem_eq_of_eq (i := 3) (by rw [h4]; omega)
        (Nat.sub_lt hpos zero_lt_one) (by omega) ▸ hx))
      (h3T x hx)
  have h3 : (runBlocks S T).length = 3 := by rw [← hlen_eq] at hge3 hle4; omega
  exact confinement_of_runCount_eq_three_S_outer hT.nonempty (by omega) hsep h3 h0S

private theorem relaxed_confinement_arith (N' ε δ ℓ r α β x z : ℕ)
    (hδ : 2 ≤ δ) (hδℓ : δ ≤ ℓ) (hδr : δ ≤ r) (hδα : δ ≤ α) (hδβ : δ ≤ β)
    (hxℓ : x + δ ≤ ℓ) (hzα : z + δ ≤ x + 2 * α) (hNr : N' + δ ≤ z + 2 * β + r)
    (hLS : (r + 2) * α ≤ N' + ε) (hLT : (ℓ + 2) * β ≤ N' + ε) : δ * (δ - 1) ≤ ε := by
  obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 2 := ⟨δ - 2, by omega⟩
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hr_mul : r' * (δ' + 2) ≤ r' * α := Nat.mul_le_mul_left r' hδα
  have hℓ_mul : ℓ' * (δ' + 2) ≤ ℓ' * β := Nat.mul_le_mul_left ℓ' hδβ
  have hδ_mul : δ' * (2 * δ' + 4) ≤ δ' * (ℓ' + r' + 4) := Nat.mul_le_mul_left δ' (by omega)
  have hsum : N' + 3 * (δ' + 2) ≤ ℓ' + r' + 4 + 2 * α + 2 * β := by omega
  have h1 : (r' + 4) * α ≤ N' + ε := by linarith
  have h2 : (ℓ' + 4) * β ≤ N' + ε := by linarith
  have hmul : (δ' + 2) * (δ' + 1) ≤ ε := by nlinarith
  simpa using hmul

private theorem relaxed_confinement_four_aux {N ε δ : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hLS : HasRelaxedLengthBound N ε S) (hLT : HasRelaxedLengthBound N ε T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (hδ : 2 ≤ δ)
    (h4 : (runBlocks S T).length = 4) (h0S : ∀ x ∈ (runBlocks S T)[0]'(by rw [h4]; omega), x ∈ S) :
    δ * (δ - 1) ≤ ε := by
  have hdisj := sep_disjoint (by omega : 1 ≤ δ) hsep
  have h1T := runBlocks_step_S (by rw [h4]; omega) h0S
  have h2S := runBlocks_step_T hdisj (by rw [h4]; omega) h1T
  have h3T := runBlocks_step_S (by rw [h4]; omega) h2S
  have hmin_lt := (runBlocks_first_min hdisj hS.nonempty hT.nonempty (by rw [h4]; omega) h0S).2
  have hsw := runBlocks_eq_swap hdisj
  have hmax_lt := (runBlocks_last_max hdisj.symm hT.nonempty hS.nonempty (by rw [hsw, h4]; omega)
    (fun x hx => h3T x (mem_runBlocks_swap hdisj _ (by rw [h4]; omega) (by rw [hsw, h4]) hx))).2
  let c := S.min' hS.nonempty; let d := N - T.max' hT.nonempty
  have hTmaxN := hT.1.le_bound (Finset.max'_mem T hT.nonempty)
  have hSmin_c : c ≤ S.min' hS.nonempty := le_rfl
  have hSmax_d : S.max' hS.nonempty + d ≤ N := by dsimp only [d]; omega
  have hTmin_c : c ≤ T.min' hT.nonempty := hmin_lt.le
  have hTmax_d : T.max' hT.nonempty + d ≤ N := by dsimp only [d]; omega
  let N' := N - c - d; let S' := S.image (· - c); let T' := T.image (· - c)
  have hS' := isSectorFilled_sub hS hSmin_c hSmax_d
  have hT' := isSectorFilled_sub hT hTmin_c hTmax_d
  have hLS' := hasRelaxedLengthBound_sub hLS hSmin_c hSmax_d
  have hLT' := hasRelaxedLengthBound_sub hLT hTmin_c hTmax_d
  have hsep' := sep_sub (fun x hx => Finset.min'_le S x hx)
    (fun y hy => le_trans hmin_lt.le (Finset.min'_le T y hy)) hsep
  have hdisj' := sep_disjoint (by omega : 1 ≤ δ) hsep'
  have h4' : (runBlocks S' T').length = 4 := by
    rw [runBlocks_length_eq, runCount_sub (fun x hx => Finset.min'_le S x hx)
      (fun y hy => le_trans hmin_lt.le (Finset.min'_le T y hy)), ← runBlocks_length_eq, h4]
  have hS'min0 : S'.min' hS'.nonempty = 0 := by rw [min'_image_sub_right hS.nonempty]; simp [c]
  have hT'maxN : T'.max' hT'.nonempty = N' := by
    rw [max'_image_sub_right hT.nonempty]; dsimp only [N', c, d]; omega
  have h0S' : ∀ x ∈ (runBlocks S' T')[0]'(by rw [h4']; omega), x ∈ S' := by
    rcases runBlocks_mem_S_or_T 0 (by rw [h4']; omega) with h0 | h0
    · exact h0
    · exfalso; have hsw' := runBlocks_eq_swap hdisj'
      have hf := (runBlocks_first_min hdisj'.symm hT'.nonempty hS'.nonempty
        (by rw [hsw', h4']; omega)
        (fun x hx => h0 x (mem_runBlocks_swap hdisj' _ (by rw [h4']; omega) rfl hx))).2
      rw [hS'min0, min'_image_sub_right hT.nonempty] at hf; omega
  have h1T' := runBlocks_step_S (by rw [h4']; omega) h0S'
  have h2S' := runBlocks_step_T hdisj' (by rw [h4']; omega) h1T'
  have h3T' := runBlocks_step_S (by rw [h4']; omega) h2S'
  obtain ⟨i, hi, hi_w, hi_g, _, _, _, hy_eq, _, hmidS'⟩ :=
    gap_of_alt_runs hS'.1 hsep' (by omega) 0 1 2 rfl rfl (by rw [h4']; omega) h0S' h1T' h2S'
  let x := ((runBlocks S' T')[0]'(by rw [h4']; omega)).getLast
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _))
  let y := ((runBlocks S' T')[2]'(by rw [h4']; omega))[0]'(List.length_pos_iff.mpr
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _)))
  let α := (gapHalfLengths S')[i]'hi_g; have hsw' := runBlocks_eq_swap hdisj'
  obtain ⟨j, hj, hj_w, hj_g, _, _, _, hw_eq, _, hmidT'⟩ :=
    gap_of_alt_runs hT'.1 (sep_symm hsep') (by omega) 1 2 3 rfl rfl (by rw [hsw', h4']; omega)
      (fun a ha => h1T' a (mem_runBlocks_swap hdisj' _ (by rw [h4']; omega) rfl ha))
      (fun a ha => h2S' a (mem_runBlocks_swap hdisj' _ (by rw [h4']; omega) rfl ha))
      (fun a ha => h3T' a (mem_runBlocks_swap hdisj' _ (by rw [h4']; omega) rfl ha))
  let z := ((runBlocks T' S')[1]'(by rw [hsw', h4']; omega)).getLast
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _))
  let w := ((runBlocks T' S')[3]'(by rw [hsw', h4']; omega))[0]'(List.length_pos_iff.mpr
    (splitRuns_ne_nil _ _ _ (List.getElem_mem _)))
  let β := (gapHalfLengths T')[j]'hj_g
  let ℓ := T'.min' hT'.nonempty; let r := N' - S'.max' hS'.nonempty
  have hS'max_le := hS'.1.le_bound (Finset.max'_mem S' hS'.nonempty)
  have hδℓ : δ ≤ ℓ := by
    have hlt := (runBlocks_first_min hdisj' hS'.nonempty hT'.nonempty (by rw [h4']; omega) h0S').2
    rw [hS'min0] at hlt
    rcases sep_lt_or_gt hsep' (hS'min0 ▸ Finset.min'_mem S' hS'.nonempty)
      (Finset.min'_mem T' hT'.nonempty) with h | h <;> omega
  have hδr : δ ≤ r := by
    have hmax' := (runBlocks_last_max hdisj'.symm hT'.nonempty hS'.nonempty
      (by rw [hsw', h4']; omega)
      (fun a ha =>
        h3T' a (mem_runBlocks_swap hdisj' _ (by rw [h4']; omega) (by rw [hsw', h4']) ha))).2
    rw [hT'maxN] at hmax'
    rcases sep_lt_or_gt hsep' (Finset.max'_mem S' hS'.nonempty)
      (hT'maxN ▸ Finset.max'_mem T' hT'.nonempty) with h | h <;> omega
  have hℓ_in : ℓ ∈ (runBlocks S' T')[1]'(by rw [h4']; omega) := by
    change T'.min' hT'.nonempty ∈ (runBlocks S' T')[1]'(by rw [h4']; omega)
    rw [← runBlocks_snd_min hdisj' hT'.nonempty (by rw [h4']; omega) h0S' h1T']
    exact List.getElem_mem _
  have hS'max_in : S'.max' hS'.nonempty ∈ (runBlocks S' T')[2]'(by rw [h4']; omega) := by
    obtain ⟨k, hk, hmem⟩ :=
      mem_runBlocks_of_mem (Finset.mem_union_left T' (Finset.max'_mem S' hS'.nonempty))
    rcases (by rw [h4'] at hk; omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exfalso; have hlt := splitRuns_pairwise_lt ((S' ∪ T').sortedLT_sort) hk
        (by rw [h4']; omega : 2 < (runBlocks S' T').length) (by omega) _ hmem y (List.getElem_mem _)
      have hyS' := h2S' y (List.getElem_mem _); have := Finset.le_max' S' y hyS'; omega
    · exact absurd (Finset.max'_mem S' hS'.nonempty) (Finset.disjoint_right.mp hdisj' (h1T' _ hmem))
    · exact hmem
    · exact absurd (Finset.max'_mem S' hS'.nonempty) (Finset.disjoint_right.mp hdisj' (h3T' _ hmem))
  have hxℓ := (hmidS' ℓ hℓ_in).1; have hℓy := (hmidS' ℓ hℓ_in).2
  have hzy := (hmidT' y (mem_runBlocks_swap_symm hdisj'
    (by rw [h4']; omega) (by rw [hsw', h4']; omega) rfl (List.getElem_mem _))).1
  have hzM := (hmidT' _ (mem_runBlocks_swap_symm hdisj'
    (by rw [h4']; omega) (by rw [hsw', h4']; omega) rfl hS'max_in)).1
  have hMw := (hmidT' _ (mem_runBlocks_swap_symm hdisj'
    (by rw [h4']; omega) (by rw [hsw', h4']; omega) rfl hS'max_in)).2
  have hLS_α := hLS'.2 α (List.getElem_mem hi_g)
  rw [leftWeight_of_nonempty hS'.nonempty, rightWeight_of_nonempty hS'.nonempty,
    hS'min0, zero_add] at hLS_α
  have hLT_β := hLT'.2 β (List.getElem_mem hj_g)
  rw [leftWeight_of_nonempty hT'.nonempty, rightWeight_of_nonempty hT'.nonempty,
    hT'maxN, Nat.sub_self, add_zero] at hLT_β
  have hδα : δ ≤ α := by
    dsimp only [x, y, α, S', T', N', c, d] at hxℓ hℓy hy_eq ⊢; omega
  have hδβ : δ ≤ β := by
    dsimp only [z, w, β, S', T', N', c, d] at hzM hMw hw_eq ⊢; omega
  have hzα : z + δ ≤ x + 2 * α := by
    dsimp only [x, y, z, α, S', T', N', c, d] at hzy hy_eq ⊢; omega
  have hNr : N' + δ ≤ z + 2 * β + r := by
    dsimp only [z, w, β, r, S', T', N', c, d] at hMw hw_eq hS'max_le ⊢; omega
  exact relaxed_confinement_arith N' ε δ ℓ r α β x z hδ hδℓ hδr hδα hδβ hxℓ hzα hNr hLS_α hLT_β

/-- Quantitative four-run inequality: if `runCount S T = 4` under relaxed length bounds with
allowance `ε` and separation `δ ≥ 2`, then `δ * (δ - 1) ≤ ε`. -/
theorem relaxed_confinement_of_runCount_eq_four {N ε δ : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hLS : HasRelaxedLengthBound N ε S) (hLT : HasRelaxedLengthBound N ε T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (hδ : 2 ≤ δ)
    (h4 : runCount S T = 4) : δ * (δ - 1) ≤ ε := by
  have hdisj := sep_disjoint (by omega : 1 ≤ δ) hsep
  have hlen : (runBlocks S T).length = 4 := by rw [runBlocks_length_eq]; exact h4
  rcases runBlocks_mem_S_or_T 0 (by rw [hlen]; omega) with h0S | h0T
  · exact relaxed_confinement_four_aux hS hT hLS hLT hsep hδ hlen h0S
  · have hsw := runBlocks_eq_swap hdisj
    exact relaxed_confinement_four_aux hT hS hLT hLS (sep_symm hsep) hδ (by rw [hsw]; exact hlen)
      (fun x hx => h0T x (mem_runBlocks_swap hdisj _ (by rw [hlen]; omega) rfl hx))

/-- Quantitative confinement under relaxed length bounds: if two sector-filled sequences with
overlapping hulls and separation `δ ≥ 2` satisfy `(L + R + 2) * h ≤ N + ε` and neither lies in
a single gap of the other, then `δ * (δ - 1) ≤ ε`. -/
theorem relaxed_confinement {N ε δ : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hLS : HasRelaxedLengthBound N ε S) (hLT : HasRelaxedLengthBound N ε T)
    (hoverlap : max (S.min' hS.nonempty) (T.min' hT.nonempty) ≤
      min (S.max' hS.nonempty) (T.max' hT.nonempty))
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (hδ : 2 ≤ δ)
    (hnoS : ¬ ∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧ (∀ z ∈ S, z ≤ x ∨ y ≤ z) ∧
      x + δ ≤ T.min' hT.nonempty ∧ T.max' hT.nonempty + δ ≤ y)
    (hnoT : ¬ ∃ x y, x ∈ T ∧ y ∈ T ∧ x < y ∧ (∀ z ∈ T, z ≤ x ∨ y ≤ z) ∧
      x + δ ≤ S.min' hS.nonempty ∧ S.max' hS.nonempty + δ ≤ y) :
    δ * (δ - 1) ≤ ε := by
  have hdisj := sep_disjoint (by omega : 1 ≤ δ) hsep
  have hge3 := runCount_ge_three_of_overlap hdisj hS.nonempty hT.nonempty
    (le_trans (le_max_left _ _) (le_trans hoverlap (min_le_right _ _)))
    (le_trans (le_max_right _ _) (le_trans hoverlap (min_le_left _ _)))
  have hle4 := runCount_le_four hS hT fun s hs t ht => le_trans hδ (hsep s hs t ht)
  rcases (by omega : runCount S T = 3 ∨ runCount S T = 4) with h3 | h4
  · exfalso
    rcases confinement_of_runCount_eq_three hS.nonempty hT.nonempty (by omega) hsep h3 with h | h
    · exact hnoS h
    · exact hnoT h
  · exact relaxed_confinement_of_runCount_eq_four hS hT hLS hLT hsep hδ h4

/-- Four-runs exclusion: two separated (`δ ≥ 2`) sector-filled sequences with length bounds
cannot have four alternating runs. -/
theorem runCount_ne_four {N : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hLS : HasLengthBound N S) (hLT : HasLengthBound N T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 2 ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) : runCount S T ≠ 4 := fun h4 => by
  have := relaxed_confinement_of_runCount_eq_four hS hT hLS hLT hsep le_rfl h4; omega

/-- Confinement theorem: two separated (`δ ≥ 2`) sector-filled sequences in `{0, ..., N}`
satisfying the length inequality with overlapping hulls have one in a single gap of the other. -/
theorem confinement_of_isSectorFilled_of_hasLengthBound {N δ : ℕ} {S T : Finset ℕ}
    (hS : IsSectorFilled N S) (hT : IsSectorFilled N T)
    (hLS : HasLengthBound N S) (hLT : HasLengthBound N T)
    (hoverlap : max (S.min' hS.nonempty) (T.min' hT.nonempty) ≤
      min (S.max' hS.nonempty) (T.max' hT.nonempty))
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) (hδ : 2 ≤ δ) :
    (∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧ (∀ z ∈ S, z ≤ x ∨ y ≤ z) ∧
        x + δ ≤ T.min' hT.nonempty ∧ T.max' hT.nonempty + δ ≤ y) ∨
      (∃ x y, x ∈ T ∧ y ∈ T ∧ x < y ∧ (∀ z ∈ T, z ≤ x ∨ y ≤ z) ∧
        x + δ ≤ S.min' hS.nonempty ∧ S.max' hS.nonempty + δ ≤ y) := by
  have hdisj := sep_disjoint (by omega : 1 ≤ δ) hsep
  have hsep2 : ∀ s ∈ S, ∀ t ∈ T, 2 ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) :=
    fun s hs t ht => le_trans hδ (hsep s hs t ht)
  have hge3 := runCount_ge_three_of_overlap hdisj hS.nonempty hT.nonempty
    (le_trans (le_max_left _ _) (le_trans hoverlap (min_le_right _ _)))
    (le_trans (le_max_right _ _) (le_trans hoverlap (min_le_left _ _)))
  have hle4 := runCount_le_four hS hT hsep2; have hne4 := runCount_ne_four hS hT hLS hLT hsep2
  exact confinement_of_runCount_eq_three hS.nonempty hT.nonempty (by omega) hsep (by omega)

/-! ### Sharpness witness for the length inequality -/

private theorem sort_remark_S : ({0, 6, 8} : Finset ℕ).sort (· ≤ ·) = [0, 6, 8] := by
  have h : ([0, 6, 8] : List ℕ).toFinset = {0, 6, 8} := by decide
  rw [← h]; exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

private theorem sort_remark_T : ({2, 4, 10} : Finset ℕ).sort (· ≤ ·) = [2, 4, 10] := by
  have h : ([2, 4, 10] : List ℕ).toFinset = {2, 4, 10} := by decide
  rw [← h]; exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

private theorem sort_remark_U :
    (({0, 6, 8} : Finset ℕ) ∪ {2, 4, 10}).sort (· ≤ ·) = [0, 2, 4, 6, 8, 10] := by
  have h : ([0, 2, 4, 6, 8, 10] : List ℕ).toFinset = ({0, 6, 8} : Finset ℕ) ∪ {2, 4, 10} := by
    decide
  rw [← h]; exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

private theorem remark_S_weights : orderedWeights 10 ({0, 6, 8} : Finset ℕ) = [0, 3, 1, 2] := by
  have hmin : ({0, 6, 8} : Finset ℕ).min' (by decide) = 0 := by decide
  have hmax : ({0, 6, 8} : Finset ℕ).max' (by decide) = 8 := by decide
  simp [orderedWeights_of_nonempty, leftWeight_of_nonempty, rightWeight_of_nonempty,
    hmin, hmax, gapHalfLengths_def, sort_remark_S]

private theorem remark_T_weights : orderedWeights 10 ({2, 4, 10} : Finset ℕ) = [2, 1, 3, 0] := by
  have hmin : ({2, 4, 10} : Finset ℕ).min' (by decide) = 2 := by decide
  have hmax : ({2, 4, 10} : Finset ℕ).max' (by decide) = 10 := by decide
  simp [orderedWeights_of_nonempty, leftWeight_of_nonempty, rightWeight_of_nonempty,
    hmin, hmax, gapHalfLengths_def, sort_remark_T]

/-- Witness `S = {0, 6, 8}` at `N = 10` satisfies the exact sector-filling condition. -/
theorem remark_S_isExactSectorFilled : IsExactSectorFilled 10 ({0, 6, 8} : Finset ℕ) := by
  have hlen : (orderedWeights 10 ({0, 6, 8} : Finset ℕ)).length = 4 := by
    rw [remark_S_weights]; rfl
  refine ⟨by rw [isEvenGapSeq_def]; decide, fun ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hab ha hb => ?_⟩
  rw [hlen] at ha_lt hb_lt
  simp only [Fin.mk_lt_mk, Fin.getElem_fin, interveningWeight_def, remark_S_weights] at hab ha hb ⊢
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
      List.length_nil] at hab ha hb ⊢ <;> (try contradiction) <;> decide

/-- Witness `T = {2, 4, 10}` at `N = 10` satisfies the exact sector-filling condition. -/
theorem remark_T_isExactSectorFilled : IsExactSectorFilled 10 ({2, 4, 10} : Finset ℕ) := by
  have hlen : (orderedWeights 10 ({2, 4, 10} : Finset ℕ)).length = 4 := by
    rw [remark_T_weights]; rfl
  refine ⟨by rw [isEvenGapSeq_def]; decide, fun ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hab ha hb => ?_⟩
  rw [hlen] at ha_lt hb_lt
  simp only [Fin.mk_lt_mk, Fin.getElem_fin, interveningWeight_def, remark_T_weights] at hab ha hb ⊢
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
      List.length_nil] at hab ha hb ⊢ <;> (try contradiction) <;> decide

/-- Witnesses `S = {0, 6, 8}` and `T = {2, 4, 10}` are separated by distance at least `2`. -/
theorem remark_sep : ∀ s ∈ ({0, 6, 8} : Finset ℕ), ∀ t ∈ ({2, 4, 10} : Finset ℕ),
    2 ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) := by decide

/-- Witnesses `S = {0, 6, 8}` and `T = {2, 4, 10}` have four alternating runs. -/
theorem remark_runCount : runCount ({0, 6, 8} : Finset ℕ) ({2, 4, 10} : Finset ℕ) = 4 := by
  rw [runCount_def, sort_remark_U]; decide

/-- Witnesses `S = {0, 6, 8}` and `T = {2, 4, 10}` have overlapping convex hulls. -/
theorem remark_overlap :
    max (({0, 6, 8} : Finset ℕ).min' (by decide)) (({2, 4, 10} : Finset ℕ).min' (by decide)) ≤
      min (({0, 6, 8} : Finset ℕ).max' (by decide))
        (({2, 4, 10} : Finset ℕ).max' (by decide)) := by decide

/-- Witness `S = {0, 6, 8}` fails the exact length inequality at `N = 10`. -/
theorem remark_not_hasLengthBound_S : ¬ HasLengthBound 10 ({0, 6, 8} : Finset ℕ) := by
  have hmin : ({0, 6, 8} : Finset ℕ).min' (by decide) = 0 := by decide
  have hmax : ({0, 6, 8} : Finset ℕ).max' (by decide) = 8 := by decide
  simp [hasLengthBound_iff_relaxed, hasRelaxedLengthBound_def, leftWeight_of_nonempty,
    rightWeight_of_nonempty, hmin, hmax, gapHalfLengths_def, sort_remark_S]

/-- Witness `T = {2, 4, 10}` fails the exact length inequality at `N = 10`. -/
theorem remark_not_hasLengthBound_T : ¬ HasLengthBound 10 ({2, 4, 10} : Finset ℕ) := by
  have hmin : ({2, 4, 10} : Finset ℕ).min' (by decide) = 2 := by decide
  have hmax : ({2, 4, 10} : Finset ℕ).max' (by decide) = 10 := by decide
  simp [hasLengthBound_iff_relaxed, hasRelaxedLengthBound_def, leftWeight_of_nonempty,
    rightWeight_of_nonempty, hmin, hmax, gapHalfLengths_def, sort_remark_T]

/-- Witness `S = {0, 6, 8}` attains equality in the relaxed length bound with `ε = 2` at `N = 10`.
-/
theorem remark_hasRelaxedLengthBound_S : HasRelaxedLengthBound 10 2 ({0, 6, 8} : Finset ℕ) := by
  have hmin : ({0, 6, 8} : Finset ℕ).min' (by decide) = 0 := by decide
  have hmax : ({0, 6, 8} : Finset ℕ).max' (by decide) = 8 := by decide
  refine ⟨by rw [isEvenGapSeq_def]; decide, ?_⟩
  simp [leftWeight_of_nonempty, rightWeight_of_nonempty, hmin, hmax, gapHalfLengths_def,
    sort_remark_S]

/-- Witness `T = {2, 4, 10}` attains equality in the relaxed length bound with `ε = 2` at `N = 10`.
-/
theorem remark_hasRelaxedLengthBound_T : HasRelaxedLengthBound 10 2 ({2, 4, 10} : Finset ℕ) := by
  have hmin : ({2, 4, 10} : Finset ℕ).min' (by decide) = 2 := by decide
  have hmax : ({2, 4, 10} : Finset ℕ).max' (by decide) = 10 := by decide
  refine ⟨by rw [isEvenGapSeq_def]; decide, ?_⟩
  simp [leftWeight_of_nonempty, rightWeight_of_nonempty, hmin, hmax, gapHalfLengths_def,
    sort_remark_T]

end Papers.arxiv_2610_03763
