module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.Energy
public import Papers.arxiv_2605_30806.PartitionStats

/-!
# Frobenius Bit-String Correspondence for Residual Diagrams $R_a(\lambda)$

Formalizes §3 (`Sect.R`) of Miyazawa–Takagi (arXiv:2605.30806v1):
1. Bounded Young diagrams $\mathscr{P}_m^{(n)}$ (`BoundedDiag`) and balanced bit strings
   $\mathcal{H}(n + m, n)$ (`BalancedWord`).
2. The energy-preserving bijection $\mathcal{F} : \mathscr{P}_m^{(n)} \simeq \mathcal{H}(n + m, n)$
   (`diagToBitString`, `frobeniusBitEquiv`), proving `rightEnergy (diagToBitString n m R) = R.card`
   and `numZeroOne (diagToBitString n m R) = R.durfee`.
3. The path encoding $S_i(\eta)$ (`pathWalk`), its minimum realization of $\varepsilon_1$
   (`pathWalkEps1_eq_wordEps1`), and the rank-gap formula
   $\varepsilon_1(\mathcal{F}(R)) = f^{(a)}$ (`wordEps1_diagToBitString`).
4. The bit strings $p'_{R_a}(\lambda)$ (`pPrimeRWord`), $\tilde{p}'_{R_a}(\lambda)$
   (`reduceZeroOne_pPrimeRWord`), and the $\tilde{f}_1$-highest-weight bit string
   $p_{R_a}(\lambda)$ (`pRWord`), together with Example 1 (`witness_example_R_a`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram
open scoped BigOperators

/-! ### 1. Bounded Diagrams and Balanced Bit Strings -/

/-- The set $\mathscr{P}_m^{(n)}$ of Young diagrams fitting inside an $n \times m$ rectangle. -/
abbrev BoundedDiag (n m : ℕ) : Type :=
  {R : YoungDiagram // R.colLen 0 ≤ n ∧ R.rowLen 0 ≤ m}

/-- The set $\mathcal{H}(n + m, n)$ of bit strings with `n` ones (`true`) and `m` zeros
(`false`). -/
abbrev BalancedWord (n m : ℕ) : Type :=
  {w : List Bool // w.count true = n ∧ w.count false = m}

/-- Sum of `true` and `false` counts in a bit string equals its length. -/
theorem count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with | nil => rfl | cons b u ih => cases b <;> simp <;> omega

/-- Number of `true` bits in `w : BalancedWord n m`. -/
@[simp] theorem balancedWord_count_true {n m : ℕ} (w : BalancedWord n m) :
    w.1.count true = n := w.2.1

/-- Number of `false` bits in `w : BalancedWord n m`. -/
@[simp] theorem balancedWord_count_false {n m : ℕ} (w : BalancedWord n m) :
    w.1.count false = m := w.2.2

/-- Total length of `w : BalancedWord n m` is `n + m`. -/
@[simp] theorem balancedWord_length {n m : ℕ} (w : BalancedWord n m) : w.1.length = n + m := by
  rw [← count_true_add_count_false, w.2.1, w.2.2]

/-- Column-height bound for `R : BoundedDiag n m`. -/
@[simp] theorem boundedDiag_colLen_le {n m : ℕ} (R : BoundedDiag n m) :
    R.1.colLen 0 ≤ n := R.2.1

/-- Row-width bound for `R : BoundedDiag n m`. -/
@[simp] theorem boundedDiag_rowLen_le {n m : ℕ} (R : BoundedDiag n m) :
    R.1.rowLen 0 ≤ m := R.2.2

/-! ### 2. Frobenius-Pair Encoding and the Bijection $\mathcal{F}$ -/

/-- Recursive encoder from ascending Frobenius pairs `(x_k, y_k)` with running offsets `(s, t)`
to a bit string of `n - t` ones (`true`) and `m - s` zeros (`false`). -/
def frobeniusPairsToWordAux (n m s t : ℕ) : List (ℕ × ℕ) → List Bool
  | [] => List.replicate (n - t) true ++ List.replicate (m - s) false
  | (a, b) :: rest =>
    List.replicate (b - t) true ++ List.replicate (a + 1 - s) false ++
      frobeniusPairsToWordAux n m (a + 1) b rest

theorem frobeniusPairsToWordAux_nil (n m s t : ℕ) :
    frobeniusPairsToWordAux n m s t [] =
      List.replicate (n - t) true ++ List.replicate (m - s) false := (rfl)

theorem frobeniusPairsToWordAux_cons (n m s t a b : ℕ) (rest : List (ℕ × ℕ)) :
    frobeniusPairsToWordAux n m s t ((a, b) :: rest) =
      List.replicate (b - t) true ++ List.replicate (a + 1 - s) false ++
        frobeniusPairsToWordAux n m (a + 1) b rest := (rfl)

/-- Encodes a list of ascending Frobenius pairs `[(x_d, y_d), ..., (x_1, y_1)]` into a bit
string inside an `n × m` box. -/
def frobeniusPairsToWord (n m : ℕ) (ps : List (ℕ × ℕ)) : List Bool :=
  frobeniusPairsToWordAux n m 0 0 ps

theorem frobeniusPairsToWord_def (n m : ℕ) (ps : List (ℕ × ℕ)) :
    frobeniusPairsToWord n m ps = frobeniusPairsToWordAux n m 0 0 ps := (rfl)

/-- Ascending list of Frobenius pairs `[(x_d, y_d), ..., (x_1, y_1)]` of a Young diagram `R`. -/
def frobeniusPairs (R : YoungDiagram) : List (ℕ × ℕ) :=
  (R.frobeniusTop.sort (· ≤ ·)).zip (R.frobeniusBot.sort (· ≤ ·))

theorem frobeniusPairs_def (R : YoungDiagram) :
    frobeniusPairs R = (R.frobeniusTop.sort (· ≤ ·)).zip (R.frobeniusBot.sort (· ≤ ·)) := (rfl)

@[simp] theorem frobeniusPairs_bot : frobeniusPairs ⊥ = [] := by simp [frobeniusPairs_def]

/-- The bijection $\mathcal{F}$ mapping a Young diagram `R` inside `n × m` to a bit string of
`n` ones and `m` zeros. -/
def diagToBitString (n m : ℕ) (R : YoungDiagram) : List Bool :=
  frobeniusPairsToWord n m (frobeniusPairs R)

theorem diagToBitString_def (n m : ℕ) (R : YoungDiagram) :
    diagToBitString n m R = frobeniusPairsToWord n m (frobeniusPairs R) := (rfl)

@[simp] theorem diagToBitString_bot (n m : ℕ) :
    diagToBitString n m ⊥ = List.replicate n true ++ List.replicate m false := by
  simp [diagToBitString_def, frobeniusPairsToWord_def, frobeniusPairsToWordAux_nil]

private def ValidPairs (n m s t : ℕ) : List (ℕ × ℕ) → Prop
  | [] => t ≤ n ∧ s ≤ m
  | (a, b) :: rest => s ≤ a ∧ t ≤ b ∧ a < m ∧ b < n ∧ ValidPairs n m (a + 1) (b + 1) rest

private lemma validPairs_mono_t {n m s t₁ t₂ : ℕ} {ps : List (ℕ × ℕ)} (ht : t₁ ≤ t₂)
    (h : ValidPairs n m s t₂ ps) : ValidPairs n m s t₁ ps := by
  cases ps with
  | nil => exact ⟨ht.trans h.1, h.2⟩
  | cons p rest => exact ⟨h.1, ht.trans h.2.1, h.2.2⟩

private lemma validPairs_bounds {n m s t : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, ValidPairs n m s t ps →
      (∀ p ∈ ps, s ≤ p.1 ∧ p.1 < m ∧ t ≤ p.2 ∧ p.2 < n) ∧ t ≤ n ∧ s ≤ m
  | [], h => ⟨fun _ hp ↦ by simp at hp, h⟩
  | (a, b) :: rest, ⟨hsa, htb, ham, hbn, hrest⟩ => by
    obtain ⟨ih, _, _⟩ := validPairs_bounds hrest
    refine ⟨fun p hp ↦ ?_, by omega, by omega⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hsa, ham, htb, hbn⟩
    · have := ih p hmem; omega

private lemma validPairs_pairwise {n m s t : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, ValidPairs n m s t ps →
      (ps.map Prod.fst).Pairwise (· < ·) ∧ (ps.map Prod.snd).Pairwise (· < ·)
  | [], _ => ⟨List.Pairwise.nil, List.Pairwise.nil⟩
  | (a, b) :: rest, ⟨_, _, _, _, hrest⟩ => by
    obtain ⟨ih1, ih2⟩ := validPairs_pairwise hrest
    have hb := (validPairs_bounds hrest).1
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih1⟩,
      List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih2⟩⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hb p hp).1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact (hb p hp).2.2.1

private lemma validPairs_of_lists {n m : ℕ} :
    ∀ {s t : ℕ} {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ a ∈ l₁, s ≤ a ∧ a < m) → (∀ b ∈ l₂, t ≤ b ∧ b < n) → t ≤ n → s ≤ m →
      ValidPairs n m s t (l₁.zip l₂)
  | _, _, [], [], _, _, _, _, _, ht, hs => ⟨ht, hs⟩
  | _, _, [], _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _, _, _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | s, t, a :: l₁, b :: l₂, hlen, hp1, hp2, hb1, hb2, _, _ => by
    obtain ⟨ha_lt, hp1'⟩ := List.pairwise_cons.mp hp1
    obtain ⟨hb_lt, hp2'⟩ := List.pairwise_cons.mp hp2
    have ha := hb1 a List.mem_cons_self; have hb := hb2 b List.mem_cons_self
    refine ⟨ha.1, hb.1, ha.2, hb.2, validPairs_of_lists (Nat.succ.inj hlen) hp1' hp2'
      (fun x hx ↦ ⟨ha_lt x hx, (hb1 x (List.mem_cons_of_mem a hx)).2⟩)
      (fun y hy ↦ ⟨hb_lt y hy, (hb2 y (List.mem_cons_of_mem b hy)).2⟩) hb.2 ha.2⟩

private lemma pairwise_lt_of_pairwise_le_of_nodup {l : List ℕ}
    (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    obtain ⟨ha, hle'⟩ := List.pairwise_cons.mp hle
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    exact List.pairwise_cons.mpr ⟨fun x hx ↦ lt_of_le_of_ne (ha x hx) (fun he ↦ hna (he ▸ hx)),
      ih hle' hnd'⟩

private lemma sort_toFinset_eq_of_pairwise_lt {l : List ℕ} (hlt : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l := by
  have hperm : List.Perm (l.toFinset.sort (· ≤ ·)) l :=
    (List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·)) hlt.nodup).mpr fun x ↦ by
      simp [Finset.mem_sort, List.mem_toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (l.toFinset.pairwise_sort (· ≤ ·)) (hlt.imp Nat.le_of_lt)

/-- Explicit `List.ofFn` representation of `frobeniusPairs R` in increasing order
`[(x_{d-1}, y_{d-1}), ..., (x_0, y_0)]`. -/
theorem frobeniusPairs_eq_ofFn (R : YoungDiagram) : frobeniusPairs R =
    List.ofFn fun k : Fin R.durfee ↦
      (R.frobeniusArm (R.durfee - 1 - k.1), R.frobeniusLeg (R.durfee - 1 - k.1)) := by
  let f : Fin R.durfee → ℕ := fun k ↦ R.frobeniusArm (R.durfee - 1 - k.1)
  let g : Fin R.durfee → ℕ := fun k ↦ R.frobeniusLeg (R.durfee - 1 - k.1)
  have hf_lt : (List.ofFn f).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, f]; exact R.frobeniusArm_lt_frobeniusArm (by omega) (by omega)
  have hg_lt : (List.ofFn g).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, g]; exact R.frobeniusLeg_lt_frobeniusLeg (by omega) (by omega)
  have htop : (List.ofFn f).toFinset = R.frobeniusTop := by
    ext x; simp only [List.mem_toFinset, List.mem_ofFn, mem_frobeniusTop_iff, f]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨R.durfee - 1 - k.1, by omega, hk⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
    exact ⟨⟨R.durfee - 1 - i, by omega⟩,
      by simpa [show R.durfee - 1 - (R.durfee - 1 - i) = i by omega] using h⟩
  have hbot : (List.ofFn g).toFinset = R.frobeniusBot := by
    ext y; simp only [List.mem_toFinset, List.mem_ofFn, mem_frobeniusBot_iff, g]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨R.durfee - 1 - k.1, by omega, hk⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
    exact ⟨⟨R.durfee - 1 - i, by omega⟩,
      by simpa [show R.durfee - 1 - (R.durfee - 1 - i) = i by omega] using h⟩
  have h1 : R.frobeniusTop.sort (· ≤ ·) = List.ofFn f := by
    rw [← htop]; exact sort_toFinset_eq_of_pairwise_lt hf_lt
  have h2 : R.frobeniusBot.sort (· ≤ ·) = List.ofFn g := by
    rw [← hbot]; exact sort_toFinset_eq_of_pairwise_lt hg_lt
  rw [frobeniusPairs_def, h1, h2]
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_zip, List.getElem_ofFn, f, g]

private lemma validPairs_frobeniusPairs {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) :
    ValidPairs n m 0 0 (frobeniusPairs R) := by
  rw [frobeniusPairs_def]
  refine validPairs_of_lists (by simp)
    (pairwise_lt_of_pairwise_le_of_nodup (R.frobeniusTop.pairwise_sort _)
      (R.frobeniusTop.sort_nodup _))
    (pairwise_lt_of_pairwise_le_of_nodup (R.frobeniusBot.pairwise_sort _)
      (R.frobeniusBot.sort_nodup _))
    (fun a ha ↦ ⟨Nat.zero_le a, ?_⟩) (fun b hb ↦ ⟨Nat.zero_le b, ?_⟩) (Nat.zero_le n)
    (Nat.zero_le m)
  · rw [Finset.mem_sort, mem_frobeniusTop_iff] at ha; obtain ⟨i, hi, rfl⟩ := ha
    have hm_row : i < R.rowLen i := mem_iff_lt_rowLen.mp
      ((lt_durfeeRect_iff (a := 0) (μ := R)).mp (by rw [durfeeRect_zero]; exact hi))
    have hanti := R.rowLen_anti 0 i (Nat.zero_le i); rw [frobeniusArm_eq_rowLen_sub]; omega
  · rw [Finset.mem_sort, mem_frobeniusBot_iff] at hb; obtain ⟨i, hi, rfl⟩ := hb
    have hn_col : i < R.colLen i := mem_iff_lt_colLen.mp
      ((lt_durfeeRect_iff (a := 0) (μ := R)).mp (by rw [durfeeRect_zero]; exact hi))
    have hanti := R.colLen_anti 0 i (Nat.zero_le i); rw [frobeniusLeg_eq_colLen_sub]; omega

private lemma eq_replicate_of_forall_eq {α : Type*} {a : α} :
    ∀ {l : List α}, (∀ x ∈ l, x = a) → l = List.replicate l.length a
  | [], _ => rfl
  | x :: u, h => by
    have hx : x = a := h x List.mem_cons_self
    have hu : u = List.replicate u.length a :=
      eq_replicate_of_forall_eq fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    rw [hx, List.length_cons, List.replicate_succ]; exact congrArg (a :: ·) hu

private lemma dropWhile_id_head?_eq {w : List Bool} :
    w.dropWhile id = [] ∨ (w.dropWhile id).head? = some false := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b u ih => cases b with | true => simpa using ih | false => exact Or.inr rfl

private lemma dropWhile_not_head?_eq {w : List Bool} :
    w.dropWhile (!·) = [] ∨ (w.dropWhile (!·)).head? = some true := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b u ih => cases b with | false => simpa using ih | true => exact Or.inr rfl

private lemma takeWhile_not_dropWhile_pos {w : List Bool}
    (hw : (w.dropWhile id).dropWhile (!·) ≠ []) :
    1 ≤ ((w.dropWhile id).takeWhile (!·)).length := by
  rcases dropWhile_id_head?_eq (w := w) with h | h
  · rw [h, List.dropWhile_nil] at hw; exact absurd rfl hw
  · rcases hdw : w.dropWhile id with _ | ⟨b, r⟩
    · rw [hdw] at h; simp at h
    · rw [hdw, List.head?_cons, Option.some.injEq] at h; subst h; simp

private lemma mem_takeWhile_of_mem {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | a :: t, x, hx => by
    rw [List.takeWhile_cons] at hx; split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact mem_takeWhile_of_mem hx'
    · simp at hx

private lemma word_decomp_runs (w : List Bool) :
    let dt := (w.takeWhile id).length
    let w₁ := w.dropWhile id
    let df := (w₁.takeWhile (!·)).length
    let w₂ := w₁.dropWhile (!·)
    w = List.replicate dt true ++ List.replicate df false ++ w₂ := by
  dsimp only
  have ht : w.takeWhile id = List.replicate (w.takeWhile id).length true :=
    eq_replicate_of_forall_eq fun b hb ↦ by simpa using mem_takeWhile_of_mem hb
  have hf : (w.dropWhile id).takeWhile (!·) =
      List.replicate ((w.dropWhile id).takeWhile (!·)).length false :=
    eq_replicate_of_forall_eq fun b hb ↦ by simpa using mem_takeWhile_of_mem hb
  rw [← ht, ← hf, List.append_assoc, List.takeWhile_append_dropWhile,
    List.takeWhile_append_dropWhile]

private lemma takeWhile_replicate_true_append (k : ℕ) {u : List Bool}
    (hu : u = [] ∨ u.head? = some false) :
    (List.replicate k true ++ u).takeWhile id = List.replicate k true ∧
      (List.replicate k true ++ u).dropWhile id = u := by
  induction k with
  | zero =>
    rcases hu with rfl | hu
    · simp
    · rcases u with _ | ⟨b, r⟩
      · simp at hu
      · simp only [List.head?_cons, Option.some.injEq] at hu; subst hu; simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [List.takeWhile_cons, id_eq, ↓reduceIte, List.dropWhile_cons, ih.1, ih.2, and_self]

private lemma takeWhile_replicate_false_append (k : ℕ) {u : List Bool}
    (hu : u = [] ∨ u.head? = some true) :
    (List.replicate k false ++ u).takeWhile (!·) = List.replicate k false ∧
      (List.replicate k false ++ u).dropWhile (!·) = u := by
  induction k with
  | zero =>
    rcases hu with rfl | hu
    · simp
    · rcases u with _ | ⟨b, r⟩
      · simp at hu
      · simp only [List.head?_cons, Option.some.injEq] at hu; subst hu; simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [List.takeWhile_cons, Bool.not_false, ↓reduceIte, List.dropWhile_cons, ih.1, ih.2,
      and_self]

/-- Recursive decoder recovering ascending Frobenius pairs from a bit string's `01`-run
decomposition with running offsets `(s, t)`. -/
def wordToFrobeniusPairsAux (s t : ℕ) (w : List Bool) : List (ℕ × ℕ) :=
  let dt := (w.takeWhile id).length
  let w₁ := w.dropWhile id
  let df := (w₁.takeWhile (!·)).length
  let w₂ := w₁.dropWhile (!·)
  if _h : w₂ = [] then []
  else (s + df - 1, t + dt) :: wordToFrobeniusPairsAux (s + df) (t + dt) w₂
termination_by w.length
decreasing_by
  have h1 := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := w))
  have h2 := congrArg List.length
    (List.takeWhile_append_dropWhile (p := (!·)) (l := w.dropWhile id))
  have hpos := takeWhile_not_dropWhile_pos ‹_›
  simp only [List.length_append] at h1 h2; omega

/-- Decodes a bit string `w` into its ascending Frobenius pairs. -/
def wordToFrobeniusPairs (w : List Bool) : List (ℕ × ℕ) :=
  wordToFrobeniusPairsAux 0 0 w

theorem wordToFrobeniusPairs_def (w : List Bool) :
    wordToFrobeniusPairs w = wordToFrobeniusPairsAux 0 0 w := (rfl)

private lemma wordToFrobeniusPairsAux_valid_aux :
    ∀ (N : ℕ) (w : List Bool), w.length ≤ N → ∀ s t : ℕ,
      ValidPairs (t + w.count true) (s + w.count false) s t (wordToFrobeniusPairsAux s t w) ∧
        ((w = [] ∨ w.head? = some true) → ∀ p ∈ wordToFrobeniusPairsAux s t w, t < p.2)
  | N, w, hN, s, t => by
    rw [wordToFrobeniusPairsAux]
    set dt := (w.takeWhile id).length; set w₁ := w.dropWhile id
    set df := (w₁.takeWhile (!·)).length; set w₂ := w₁.dropWhile (!·)
    have hdec : w = List.replicate dt true ++ List.replicate df false ++ w₂ := word_decomp_runs w
    split_ifs with hw₂
    · refine ⟨?_, fun _ _ hp ↦ by simp at hp⟩
      rw [hw₂, List.append_nil] at hdec; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · have hpos : 1 ≤ df := takeWhile_not_dropWhile_pos hw₂
      have hw₂_head : w₂.head? = some true :=
        (dropWhile_not_head?_eq (w := w₁)).resolve_left hw₂
      have hw₂_true : 1 ≤ w₂.count true := by
        rcases w₂ with _ | ⟨b, r⟩
        · exact absurd rfl hw₂
        · simp only [List.head?_cons, Option.some.injEq] at hw₂_head; subst hw₂_head; simp
      have hw₂_len : w₂.length < w.length := by
        have := congrArg List.length hdec
        simp only [List.length_append, List.length_replicate] at this; omega
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩; subst hN'
      obtain ⟨ihv, ihgt⟩ := wordToFrobeniusPairsAux_valid_aux N' w₂ (by omega) (s + df) (t + dt)
      have hcT : w.count true = dt + w₂.count true := by
        conv_lhs => rw [hdec]; simp [List.count_append, List.count_replicate]
      have hcF : w.count false = df + w₂.count false := by
        conv_lhs => rw [hdec]; simp [List.count_append, List.count_replicate]
      have hres_valid : ValidPairs (t + w.count true) (s + w.count false)
          (s + df - 1 + 1) (t + dt + 1) (wordToFrobeniusPairsAux (s + df) (t + dt) w₂) := by
        rw [show s + df - 1 + 1 = s + df by omega, hcT, hcF,
          show t + (dt + w₂.count true) = (t + dt) + w₂.count true by omega,
          show s + (df + w₂.count false) = (s + df) + w₂.count false by omega]
        cases hres : wordToFrobeniusPairsAux (s + df) (t + dt) w₂ with
        | nil => rw [hres] at ihv; exact ⟨by omega, ihv.2⟩
        | cons p rest =>
          rw [hres] at ihv ihgt
          have hp2 : t + dt < p.2 := ihgt (Or.inr hw₂_head) p List.mem_cons_self
          exact ⟨ihv.1, by omega, ihv.2.2⟩
      refine ⟨⟨by omega, by omega, by omega, by omega, hres_valid⟩, fun hw p hp ↦ ?_⟩
      have hdt_pos : 1 ≤ dt := by
        rcases hw with rfl | hhd
        · simp at hdec; simp [hdec] at hw₂
        · rcases w with _ | ⟨b, u⟩
          · simp at hhd
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd; simp [dt]
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact by dsimp only; omega
      · have := ihgt (Or.inr hw₂_head) p hmem; omega

private lemma validPairs_wordToFrobeniusPairs (w : List Bool) :
    ValidPairs (w.count true) (w.count false) 0 0 (wordToFrobeniusPairs w) := by
  simpa [wordToFrobeniusPairs_def] using
    (wordToFrobeniusPairsAux_valid_aux w.length w le_rfl 0 0).1

/-- Reconstructs a Young diagram from a bit string via its `01`-run Frobenius pairs. -/
def bitStringToDiag (w : List Bool) : YoungDiagram :=
  let ps := wordToFrobeniusPairs w
  ofFrobeniusSets (ps.map Prod.fst).toFinset (ps.map Prod.snd).toFinset (by
    obtain ⟨hp1, hp2⟩ := validPairs_pairwise (validPairs_wordToFrobeniusPairs w)
    rw [List.toFinset_card_of_nodup hp1.nodup, List.toFinset_card_of_nodup hp2.nodup,
      List.length_map, List.length_map])

theorem bitStringToDiag_def (w : List Bool) :
    bitStringToDiag w =
      let ps := wordToFrobeniusPairs w
      ofFrobeniusSets (ps.map Prod.fst).toFinset (ps.map Prod.snd).toFinset (by
        obtain ⟨hp1, hp2⟩ := validPairs_pairwise (validPairs_wordToFrobeniusPairs w)
        rw [List.toFinset_card_of_nodup hp1.nodup, List.toFinset_card_of_nodup hp2.nodup,
          List.length_map, List.length_map]) := (rfl)

private lemma bitStringToDiag_bounds (w : List Bool) :
    (bitStringToDiag w).colLen 0 ≤ w.count true ∧
      (bitStringToDiag w).rowLen 0 ≤ w.count false := by
  rw [bitStringToDiag_def]; dsimp only
  have hb := (validPairs_bounds (validPairs_wordToFrobeniusPairs w)).1
  by_cases hps : wordToFrobeniusPairs w = []
  · simp [hps, ofFrobeniusSets_empty]
  · obtain ⟨p₀, rest, hcons⟩ := List.exists_cons_of_ne_nil hps
    have hB : ((wordToFrobeniusPairs w).map Prod.snd).toFinset.Nonempty :=
      ⟨p₀.2, by simp [hcons]⟩
    have hA : ((wordToFrobeniusPairs w).map Prod.fst).toFinset.Nonempty :=
      ⟨p₀.1, by simp [hcons]⟩
    rw [colLen_zero_ofFrobeniusSets _ hB, rowLen_zero_ofFrobeniusSets _ hA]
    obtain ⟨p₁, hp₁, _⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.max'_mem _ hB))
    obtain ⟨p₂, hp₂, _⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.max'_mem _ hA))
    have h1 := (hb p₁ hp₁).2.2.2; have h2 := (hb p₂ hp₂).2.1
    exact ⟨by omega, by omega⟩

private lemma frobeniusPairs_bitStringToDiag (w : List Bool) :
    frobeniusPairs (bitStringToDiag w) = wordToFrobeniusPairs w := by
  rw [bitStringToDiag_def, frobeniusPairs_def]; dsimp only
  obtain ⟨hp1, hp2⟩ := validPairs_pairwise (validPairs_wordToFrobeniusPairs w)
  rw [frobeniusTop_ofFrobeniusSets, frobeniusBot_ofFrobeniusSets,
    sort_toFinset_eq_of_pairwise_lt hp1, sort_toFinset_eq_of_pairwise_lt hp2, List.zip_map']
  simp

private lemma frobeniusPairsToWordAux_wordToFrobeniusPairsAux :
    ∀ (N : ℕ) (w : List Bool), w.length ≤ N → ∀ s t : ℕ,
      frobeniusPairsToWordAux (t + w.count true) (s + w.count false) s t
        (wordToFrobeniusPairsAux s t w) = w
  | N, w, hN, s, t => by
    rw [wordToFrobeniusPairsAux]
    set dt := (w.takeWhile id).length; set w₁ := w.dropWhile id
    set df := (w₁.takeWhile (!·)).length; set w₂ := w₁.dropWhile (!·)
    have hdec : w = List.replicate dt true ++ List.replicate df false ++ w₂ := word_decomp_runs w
    split_ifs with hw₂
    · rw [hw₂, List.append_nil] at hdec
      have hcT : w.count true = dt := by
        conv_lhs => rw [hdec]; simp [List.count_append, List.count_replicate]
      have hcF : w.count false = df := by
        conv_lhs => rw [hdec]; simp [List.count_append, List.count_replicate]
      rw [frobeniusPairsToWordAux_nil, hcT, hcF, Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, ← hdec]
    · have hpos : 1 ≤ df := takeWhile_not_dropWhile_pos hw₂
      have hw₂_len : w₂.length < w.length := by
        have := congrArg List.length hdec
        simp only [List.length_append, List.length_replicate] at this; omega
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩; subst hN'
      have hcT : w.count true = dt + w₂.count true := by
        conv_lhs => rw [hdec]; simp [List.count_append, List.count_replicate]
      have hcF : w.count false = df + w₂.count false := by
        conv_lhs => rw [hdec]; simp [List.count_append, List.count_replicate]
      have ih := frobeniusPairsToWordAux_wordToFrobeniusPairsAux N' w₂ (by omega)
        (s + df) (t + dt)
      rw [frobeniusPairsToWordAux_cons, show (t + dt) - t = dt by omega,
        show (s + df - 1) + 1 - s = df by omega, show s + df - 1 + 1 = s + df by omega,
        hcT, hcF, show t + (dt + w₂.count true) = (t + dt) + w₂.count true by omega,
        show s + (df + w₂.count false) = (s + df) + w₂.count false by omega, ih, ← hdec]

private lemma head?_frobeniusPairsToWordAux {n m s : ℕ} :
    ∀ {t : ℕ} {ps : List (ℕ × ℕ)}, ValidPairs n m s (t + 1) ps →
      (frobeniusPairsToWordAux n m s t ps).head? = some true
  | t, [], h => by
    have ht : t + 1 ≤ n := h.1
    rw [frobeniusPairsToWordAux_nil, show n - t = (n - t - 1) + 1 by omega,
      List.replicate_succ, List.cons_append]; rfl
  | t, (a, b) :: _, h => by
    have htb : t + 1 ≤ b := h.2.1
    rw [frobeniusPairsToWordAux_cons, show b - t = (b - t - 1) + 1 by omega,
      List.replicate_succ, List.cons_append, List.cons_append]; rfl

private lemma wordToFrobeniusPairsAux_frobeniusPairsToWordAux {n m : ℕ} :
    ∀ {s t : ℕ} {ps : List (ℕ × ℕ)}, ValidPairs n m s t ps →
      wordToFrobeniusPairsAux s t (frobeniusPairsToWordAux n m s t ps) = ps
  | s, t, [], h => by
    rw [frobeniusPairsToWordAux_nil, wordToFrobeniusPairsAux]
    have h1 := takeWhile_replicate_true_append (n - t)
      (u := List.replicate (m - s) false) (by
        cases m - s with | zero => exact Or.inl rfl | succ _ => exact Or.inr rfl)
    have h2 := takeWhile_replicate_false_append (m - s) (u := []) (Or.inl rfl)
    simp only [List.append_nil] at h2
    rw [h1.2, h2.2]; simp
  | s, t, (a, b) :: rest, ⟨hsa, htb, _, _, hrest⟩ => by
    rw [frobeniusPairsToWordAux_cons, wordToFrobeniusPairsAux]
    set restW := frobeniusPairsToWordAux n m (a + 1) b rest
    have hhead : restW.head? = some true := head?_frobeniusPairsToWordAux hrest
    have hne : restW ≠ [] := by intro h; rw [h] at hhead; simp at hhead
    have h1 := takeWhile_replicate_true_append (b - t)
      (u := List.replicate (a + 1 - s) false ++ restW) (Or.inr (by
        rw [show a + 1 - s = (a - s) + 1 by omega, List.replicate_succ, List.cons_append]; rfl))
    have h2 := takeWhile_replicate_false_append (a + 1 - s) (u := restW) (Or.inr hhead)
    rw [List.append_assoc, h1.1, h1.2, h2.1, h2.2]
    split_ifs with h
    · exact absurd h hne
    · simp only [List.length_replicate, show t + (b - t) = b by omega,
        show s + (a + 1 - s) = a + 1 by omega]
      exact congrArg ((a, b) :: ·) (wordToFrobeniusPairsAux_frobeniusPairsToWordAux
        (validPairs_mono_t (Nat.le_succ b) hrest))

private lemma frobeniusPairsToWordAux_count {n m : ℕ} :
    ∀ {s t : ℕ} {ps : List (ℕ × ℕ)}, ValidPairs n m s t ps →
      (frobeniusPairsToWordAux n m s t ps).count true = n - t ∧
        (frobeniusPairsToWordAux n m s t ps).count false = m - s
  | s, t, [], ⟨htn, hsm⟩ => by
    simp [frobeniusPairsToWordAux_nil, List.count_append, List.count_replicate]
  | s, t, (a, b) :: rest, ⟨hsa, htb, ham, hbn, hrest⟩ => by
    obtain ⟨ihT, ihF⟩ := frobeniusPairsToWordAux_count (validPairs_mono_t (Nat.le_succ b) hrest)
    simp only [frobeniusPairsToWordAux_cons, List.count_append, List.count_replicate,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, beq_iff_eq, Bool.true_eq_false] at ihT ihF ⊢
    omega

/-- Number of `true` bits (`1`s) in `diagToBitString n m R` is `n`. -/
theorem diagToBitString_count_true {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) : (diagToBitString n m R).count true = n := by
  simpa [diagToBitString_def, frobeniusPairsToWord_def] using
    (frobeniusPairsToWordAux_count (validPairs_frobeniusPairs hn hm)).1

/-- Number of `false` bits (`0`s) in `diagToBitString n m R` is `m`. -/
theorem diagToBitString_count_false {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) : (diagToBitString n m R).count false = m := by
  simpa [diagToBitString_def, frobeniusPairsToWord_def] using
    (frobeniusPairsToWordAux_count (validPairs_frobeniusPairs hn hm)).2

/-- Length of `diagToBitString n m R` is `n + m`. -/
theorem diagToBitString_length {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) :
    (diagToBitString n m R).length = n + m := by
  rw [← count_true_add_count_false, diagToBitString_count_true hn hm,
    diagToBitString_count_false hn hm]

/-- The bijection $\mathcal{F} : \mathscr{P}_m^{(n)} \simeq \mathcal{H}(n + m, n)$ between
Young diagrams inside an $n \times m$ rectangle and balanced bit strings. -/
def frobeniusBitEquiv (n m : ℕ) : BoundedDiag n m ≃ BalancedWord n m where
  toFun R := ⟨diagToBitString n m R.1,
    diagToBitString_count_true R.2.1 R.2.2, diagToBitString_count_false R.2.1 R.2.2⟩
  invFun w := ⟨bitStringToDiag w.1,
    (bitStringToDiag_bounds w.1).1.trans_eq w.2.1,
    (bitStringToDiag_bounds w.1).2.trans_eq w.2.2⟩
  left_inv R := by
    ext1; dsimp only; rw [bitStringToDiag_def]; dsimp only
    rw [diagToBitString_def, frobeniusPairsToWord_def]
    have hps : wordToFrobeniusPairs (frobeniusPairsToWordAux n m 0 0 (frobeniusPairs R.1)) =
        frobeniusPairs R.1 := by
      rw [wordToFrobeniusPairs_def]
      exact wordToFrobeniusPairsAux_frobeniusPairsToWordAux (validPairs_frobeniusPairs R.2.1 R.2.2)
    have hlen : (R.1.frobeniusTop.sort (· ≤ ·)).length =
        (R.1.frobeniusBot.sort (· ≤ ·)).length := by simp
    refine eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ ?_
    · rw [frobeniusTop_ofFrobeniusSets, hps, frobeniusPairs_def]; ext a
      simp only [List.mem_toFinset, List.mem_map, Prod.exists]
      refine ⟨fun ⟨x, b, hb, hxa⟩ ↦
          hxa ▸ (Finset.mem_sort (· ≤ ·)).mp (List.of_mem_zip hb).1, fun ha ↦ ?_⟩
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)
      refine ⟨a, (R.1.frobeniusBot.sort (· ≤ ·))[i]'(by omega),
        List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega, ?_⟩, rfl⟩
      rw [List.getElem_zip, hia]
    · rw [frobeniusBot_ofFrobeniusSets, hps, frobeniusPairs_def]; ext b
      simp only [List.mem_toFinset, List.mem_map, Prod.exists]
      refine ⟨fun ⟨a, y, ha, hyb⟩ ↦
          hyb ▸ (Finset.mem_sort (· ≤ ·)).mp (List.of_mem_zip ha).2, fun hb ↦ ?_⟩
      obtain ⟨i, hi, hib⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hb)
      refine ⟨(R.1.frobeniusTop.sort (· ≤ ·))[i]'(by omega), b,
        List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega, ?_⟩, rfl⟩
      rw [List.getElem_zip, hib]
  right_inv w := by
    ext1; dsimp only
    rw [diagToBitString_def, frobeniusPairsToWord_def, frobeniusPairs_bitStringToDiag,
      wordToFrobeniusPairs_def]
    conv_rhs => rw [← frobeniusPairsToWordAux_wordToFrobeniusPairsAux w.1.length w.1 le_rfl 0 0]
    simp [w.2.1, w.2.2]

@[simp] theorem frobeniusBitEquiv_apply (n m : ℕ) (R : BoundedDiag n m) :
    (frobeniusBitEquiv n m R : List Bool) = diagToBitString n m R.1 := by
  dsimp [frobeniusBitEquiv]

@[simp] theorem frobeniusBitEquiv_symm_apply (n m : ℕ) (w : BalancedWord n m) :
    ((frobeniusBitEquiv n m).symm w : YoungDiagram) = bitStringToDiag w.1 := by
  dsimp [frobeniusBitEquiv]

private lemma getElem_bang_append_left {u v : List Bool} {i : ℕ} (hi : i < u.length) :
    (u ++ v)[i]! = u[i]! := by
  rw [getElem!_pos _ i (by simp only [List.length_append]; omega), getElem!_pos _ i hi,
    List.getElem_append_left hi]

private lemma getElem_bang_append_right {u v : List Bool} {i : ℕ} (hle : u.length ≤ i)
    (hlt : i < u.length + v.length) : (u ++ v)[i]! = v[i - u.length]! := by
  rw [getElem!_pos _ i (by simp only [List.length_append]; omega),
    getElem!_pos _ (i - u.length) (by omega), List.getElem_append_right hle]

private lemma numZeroOne_append {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) :
    numZeroOne (u ++ v) = numZeroOne u + hRight (u[u.length - 1]!) (v[0]!) + numZeroOne v := by
  have hu1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hv1 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  rw [numZeroOne_def, numZeroOne_def, numZeroOne_def, List.length_append,
    show u.length + v.length - 1 = (u.length - 1) + (1 + (v.length - 1)) by omega,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, add_zero]
  have h1 : ∑ i ∈ Finset.range (u.length - 1), hRight (u ++ v)[i]! (u ++ v)[i + 1]! =
      ∑ i ∈ Finset.range (u.length - 1), hRight u[i]! u[i + 1]! :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [getElem_bang_append_left (by omega), getElem_bang_append_left (by omega)]
  have h2 : hRight (u ++ v)[u.length - 1]! (u ++ v)[u.length - 1 + 1]! =
      hRight u[u.length - 1]! v[0]! := by
    rw [getElem_bang_append_left (by omega), getElem_bang_append_right (by omega) (by omega),
      show u.length - 1 + 1 - u.length = 0 by omega]
  have h3 : ∑ j ∈ Finset.range (v.length - 1),
      hRight (u ++ v)[u.length - 1 + (1 + j)]! (u ++ v)[u.length - 1 + (1 + j) + 1]! =
      ∑ j ∈ Finset.range (v.length - 1), hRight v[j]! v[j + 1]! :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [getElem_bang_append_right (by omega) (by omega),
        getElem_bang_append_right (by omega) (by omega),
        show u.length - 1 + (1 + j) - u.length = j by omega,
        show u.length - 1 + (1 + j) + 1 - u.length = j + 1 by omega]
  rw [h1, h2, h3, add_assoc]

private lemma rightEnergy_append {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) :
    rightEnergy (u ++ v) =
      rightEnergy u + u.length * hRight (u[u.length - 1]!) (v[0]!) +
        u.length * numZeroOne v + rightEnergy v := by
  have hu1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hv1 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  rw [rightEnergy_def, rightEnergy_def, rightEnergy_def, numZeroOne_def, List.length_append,
    show u.length + v.length - 1 = (u.length - 1) + (1 + (v.length - 1)) by omega,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, add_zero]
  have h1 : ∑ x ∈ Finset.range (u.length - 1),
      (x + 1) * hRight (u ++ v)[x]! (u ++ v)[x + 1]! =
      ∑ x ∈ Finset.range (u.length - 1), (x + 1) * hRight u[x]! u[x + 1]! :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [getElem_bang_append_left (by omega), getElem_bang_append_left (by omega)]
  have h2 : (u.length - 1 + 1) * hRight (u ++ v)[u.length - 1]! (u ++ v)[u.length - 1 + 1]! =
      u.length * hRight u[u.length - 1]! v[0]! := by
    rw [getElem_bang_append_left (by omega), getElem_bang_append_right (by omega) (by omega),
      show u.length - 1 + 1 - u.length = 0 by omega, show u.length - 1 + 1 = u.length by omega]
  have h3 : ∑ j ∈ Finset.range (v.length - 1),
      (u.length - 1 + (1 + j) + 1) * hRight (u ++ v)[u.length - 1 + (1 + j)]!
        (u ++ v)[u.length - 1 + (1 + j) + 1]! =
      u.length * (∑ j ∈ Finset.range (v.length - 1), hRight v[j]! v[j + 1]!) +
        ∑ j ∈ Finset.range (v.length - 1), (j + 1) * hRight v[j]! v[j + 1]! := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [getElem_bang_append_right (by omega) (by omega),
      getElem_bang_append_right (by omega) (by omega),
      show u.length - 1 + (1 + j) - u.length = j by omega,
      show u.length - 1 + (1 + j) + 1 - u.length = j + 1 by omega,
      show u.length - 1 + (1 + j) + 1 = u.length + (j + 1) by omega]
    ring
  rw [h1, h2, h3]; ring

private lemma numZeroOne_replicate_true_append_false (p q : ℕ) :
    numZeroOne (List.replicate p true ++ List.replicate q false) = 0 := by
  rw [numZeroOne_def]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range, List.length_append, List.length_replicate, List.length_replicate] at hi
  rw [getElem!_pos (List.replicate p true ++ List.replicate q false) i
      (by simp only [List.length_append, List.length_replicate]; omega),
    getElem!_pos (List.replicate p true ++ List.replicate q false) (i + 1)
      (by simp only [List.length_append, List.length_replicate]; omega)]
  by_cases hp : i < p
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hp),
      List.getElem_replicate, hRight_true]
  · rw [List.getElem_append_right (by simp only [List.length_replicate]; omega),
      List.getElem_append_right (by simp only [List.length_replicate]; omega),
      List.getElem_replicate, List.getElem_replicate, hRight_false_false]

private lemma rightEnergy_replicate_true_append_false (p q : ℕ) :
    rightEnergy (List.replicate p true ++ List.replicate q false) = 0 := by
  rw [rightEnergy_def]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range, List.length_append, List.length_replicate, List.length_replicate] at hi
  rw [getElem!_pos (List.replicate p true ++ List.replicate q false) i
      (by simp only [List.length_append, List.length_replicate]; omega),
    getElem!_pos (List.replicate p true ++ List.replicate q false) (i + 1)
      (by simp only [List.length_append, List.length_replicate]; omega)]
  by_cases hp : i < p
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hp),
      List.getElem_replicate, hRight_true, mul_zero]
  · rw [List.getElem_append_right (by simp only [List.length_replicate]; omega),
      List.getElem_append_right (by simp only [List.length_replicate]; omega),
      List.getElem_replicate, List.getElem_replicate, hRight_false_false, mul_zero]

private lemma map_sum_shift (s t a b : ℕ) (hsa : s ≤ a + 1) (htb : t ≤ b) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, a + 1 ≤ p.1 ∧ b ≤ p.2) →
      (ps.map fun p ↦ (p.1 + 1 - s) + (p.2 - t)).sum =
        ps.length * ((b - t) + (a + 1 - s)) +
          (ps.map fun p ↦ (p.1 + 1 - (a + 1)) + (p.2 - b)).sum
  | [], _ => by simp
  | q :: qs, h => by
    have hq := h q List.mem_cons_self
    have ih := map_sum_shift s t a b hsa htb qs fun p hp ↦ h p (List.mem_cons_of_mem q hp)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hmul : (qs.length + 1) * (b - t + (a + 1 - s)) =
        qs.length * (b - t + (a + 1 - s)) + (b - t + (a + 1 - s)) := Nat.succ_mul _ _
    omega

private lemma numZeroOne_and_rightEnergy_aux {n m : ℕ} :
    ∀ {s t : ℕ} {ps : List (ℕ × ℕ)}, ValidPairs n m s t ps →
      numZeroOne (frobeniusPairsToWordAux n m s t ps) = ps.length ∧
        rightEnergy (frobeniusPairsToWordAux n m s t ps) =
          (ps.map fun p ↦ (p.1 + 1 - s) + (p.2 - t)).sum
  | s, t, [], _ => by
    rw [frobeniusPairsToWordAux_nil, numZeroOne_replicate_true_append_false,
      rightEnergy_replicate_true_append_false]
    simp
  | s, t, (a, b) :: rest, ⟨hsa, htb, _, _, hrest⟩ => by
    obtain ⟨ihN, ihE⟩ := numZeroOne_and_rightEnergy_aux (validPairs_mono_t (Nat.le_succ b) hrest)
    set u := List.replicate (b - t) true ++ List.replicate (a + 1 - s) false
    set restW := frobeniusPairsToWordAux n m (a + 1) b rest
    have hu_ne : u ≠ [] := by
      intro h; have := congrArg List.length h; simp [u] at this; omega
    have hu_len : u.length = (b - t) + (a + 1 - s) := by simp [u]
    have hu_last : u[u.length - 1]! = false := by
      have hsub : (List.replicate (b - t) true).length ≤ u.length - 1 := by
        simp only [List.length_replicate]; omega
      rw [getElem!_pos u (u.length - 1) (by omega)]
      exact (List.getElem_append_right (as := List.replicate (b - t) true)
        (bs := List.replicate (a + 1 - s) false) hsub).trans (by simp)
    have hhead : restW.head? = some true := head?_frobeniusPairsToWordAux hrest
    have hv_ne : restW ≠ [] := by intro h; rw [h] at hhead; simp at hhead
    have hv_head : restW[0]! = true := by
      rcases restW with _ | ⟨x, r⟩
      · exact absurd rfl hv_ne
      · simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
    rw [frobeniusPairsToWordAux_cons]
    change numZeroOne (u ++ restW) = _ ∧ rightEnergy (u ++ restW) = _
    rw [numZeroOne_append hu_ne hv_ne, rightEnergy_append hu_ne hv_ne,
      numZeroOne_replicate_true_append_false, rightEnergy_replicate_true_append_false,
      hu_last, hv_head, hRight_false_true, ihN, ihE]
    have hbnd := (validPairs_bounds hrest).1
    have hsum := map_sum_shift s t a b (by omega) htb rest
      fun p hp ↦ ⟨(hbnd p hp).1, Nat.le_of_succ_le (hbnd p hp).2.2.1⟩
    refine ⟨by simp; omega, ?_⟩
    simp only [List.map_cons, List.sum_cons, zero_add, mul_one]
    rw [hu_len, hsum]; ring

/-- Number of adjacent `01` pairs in `diagToBitString n m R` equals the Durfee square side
`R.durfee`. -/
theorem numZeroOne_diagToBitString {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) :
    numZeroOne (diagToBitString n m R) = R.durfee := by
  rw [diagToBitString_def, frobeniusPairsToWord_def,
    (numZeroOne_and_rightEnergy_aux (validPairs_frobeniusPairs hn hm)).1,
    frobeniusPairs_def, List.length_zip, Finset.length_sort, Finset.length_sort,
    card_frobeniusTop, card_frobeniusBot, min_self]

/-- Energy-preservation of $\mathcal{F}$: the right energy $E_\to(\mathcal{F}(R))$ equals
the number of cells `R.card`. -/
theorem rightEnergy_diagToBitString {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) :
    rightEnergy (diagToBitString n m R) = R.card := by
  rw [diagToBitString_def, frobeniusPairsToWord_def,
    (numZeroOne_and_rightEnergy_aux (validPairs_frobeniusPairs hn hm)).2,
    frobeniusPairs_eq_ofFn, List.map_ofFn, List.sum_ofFn]
  dsimp only [Function.comp_def]; simp only [Nat.sub_zero]
  rw [card_eq_durfee_add_sum_frobenius]
  have hrev : ∑ k : Fin R.durfee, (R.frobeniusArm (R.durfee - 1 - k.1) + 1 +
      R.frobeniusLeg (R.durfee - 1 - k.1)) =
      ∑ i ∈ Finset.range R.durfee, (R.frobeniusArm i + R.frobeniusLeg i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range _ R.durfee]
    refine Finset.sum_bij (fun k _ ↦ ⟨R.durfee - 1 - k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i _ ↦ ⟨⟨R.durfee - 1 - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun k _ ↦ by dsimp only; omega)
  rw [hrev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-! ### 3. Path Walk $S_i(\eta)$ and Rank Gap $\varepsilon_1(\mathcal{F}(R)) = f^{(a)}$ -/

/-- The lattice path encoding $S_i(\eta)$ (`S_0 = 0`, `S_i = S_{i-1} + 1 - 2\eta_i`) of a bit
string `w`. -/
def pathWalk (w : List Bool) (i : ℕ) : ℤ :=
  ((w.take i).map fun b ↦ if b then (-1 : ℤ) else 1).sum

theorem pathWalk_def (w : List Bool) (i : ℕ) :
    pathWalk w i = ((w.take i).map fun b ↦ if b then (-1 : ℤ) else 1).sum := (rfl)

@[simp] theorem pathWalk_zero (w : List Bool) : pathWalk w 0 = 0 := by
  simp [pathWalk_def]

/-- Step recurrence $S_{i+1}(\eta) = S_i(\eta) + 1 - 2\eta_{i+1}$ for the path walk. -/
theorem pathWalk_succ {w : List Bool} {i : ℕ} (hi : i < w.length) :
    pathWalk w (i + 1) = pathWalk w i + 1 - 2 * if w[i] then (1 : ℤ) else 0 := by
  rw [pathWalk_def, pathWalk_def, List.take_succ_eq_append_getElem hi, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]
  cases w[i] with
  | true => simp; omega
  | false => simp

@[simp] theorem pathWalk_cons_succ (x : Bool) (u : List Bool) (i : ℕ) :
    pathWalk (x :: u) (i + 1) = (if x then (-1 : ℤ) else 1) + pathWalk u i := by
  simp [pathWalk_def, List.take_succ_cons]

theorem pathWalk_length (w : List Bool) :
    pathWalk w w.length = (w.count false : ℤ) - w.count true := by
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [List.length_cons, pathWalk_cons_succ, ih]
    cases x <;> simp <;> omega

/-- Path-minimum realization $-\min_{0 \le i \le N} S_i(\eta)$ of $\varepsilon_1(\eta)$. -/
def pathWalkEps1 (w : List Bool) : ℕ :=
  (-((Finset.range (w.length + 1)).image (pathWalk w)).min' (by simp)).toNat

theorem pathWalkEps1_def (w : List Bool) :
    pathWalkEps1 w = (-((Finset.range (w.length + 1)).image (pathWalk w)).min' (by simp)).toNat :=
  (rfl)

private lemma min_pathWalk_eq_neg_wordEps1 (w : List Bool) :
    ((Finset.range (w.length + 1)).image (pathWalk w)).min' (by simp) = -(wordEps1 w : ℤ) := by
  induction w with
  | nil => simp [pathWalk_def]
  | cons x u ih =>
    set m : ℤ := ((Finset.range (u.length + 1)).image (pathWalk u)).min' (by simp)
    set step : ℤ := if x then -1 else 1
    have hmem : m ∈ (Finset.range (u.length + 1)).image (pathWalk u) := Finset.min'_mem _ _
    obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hj
    have hle : ((Finset.range ((x :: u).length + 1)).image (pathWalk (x :: u))).min' (by simp) ≤
        min 0 (step + m) := by
      refine le_min ?_ ?_
      · exact (Finset.min'_le _ 0 (Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), pathWalk_zero _⟩))
      · exact (Finset.min'_le _ (step + m) (Finset.mem_image.mpr
          ⟨j + 1, Finset.mem_range.mpr (by simp; omega), by rw [pathWalk_cons_succ, hjm]⟩))
    have hge : min 0 (step + m) ≤
        ((Finset.range ((x :: u).length + 1)).image (pathWalk (x :: u))).min' (by simp) := by
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range, List.length_cons] at hi
      rcases i with _ | i
      · simp
      · rw [pathWalk_cons_succ]
        have him : m ≤ pathWalk u i := Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
        exact min_le_of_right_le (by omega)
    have hmin : ((Finset.range ((x :: u).length + 1)).image (pathWalk (x :: u))).min' (by simp) =
        min 0 (step + m) := le_antisymm hle hge
    rw [hmin, ih]
    cases x with
    | true => simp [step]; omega
    | false =>
      rw [wordEps1_cons_false]
      cases wordEps1 u with
      | zero => simp [step]
      | succ k => simp [step]

/-- Equivalence between the lattice-path minimum formula `pathWalkEps1` and the crystal raising
string length `wordEps1`. -/
@[simp] theorem pathWalkEps1_eq_wordEps1 (w : List Bool) : pathWalkEps1 w = wordEps1 w := by
  rw [pathWalkEps1_def, min_pathWalk_eq_neg_wordEps1]
  omega

/-- Frobenius rank gap $\max_{0 \le i \le d} (y_i - x_{i+1}) - 1$ inside height `n`
(`y_0 = n`, `x_{d+1} = -1`), matching `fStat a μ` definitionally. -/
def frobeniusRankGap (n : ℕ) (R : YoungDiagram) : ℕ :=
  let d := R.durfee
  (Finset.range (d + 1)).sup fun i ↦
    (if i = 0 then n else R.frobeniusLeg (i - 1)) -
      (if i < d then R.frobeniusArm i + 1 else 0)

theorem frobeniusRankGap_def (n : ℕ) (R : YoungDiagram) :
    frobeniusRankGap n R =
      let d := R.durfee
      (Finset.range (d + 1)).sup fun i ↦
        (if i = 0 then n else R.frobeniusLeg (i - 1)) -
          (if i < d then R.frobeniusArm i + 1 else 0) := (rfl)

theorem fStat_eq_frobeniusRankGap (a : Fin 2) (μ : YoungDiagram) :
    fStat a μ = frobeniusRankGap (durfeeRect a μ) (residualDiag a μ) := by
  rw [fStat_def, frobeniusRankGap_def]

private lemma wordEps1_replicate_true (p : ℕ) : wordEps1 (List.replicate p true) = p := by
  induction p with
  | zero => simp
  | succ p ih => rw [List.replicate_succ, wordEps1_cons_true, ih]; omega

private lemma wordPhi1_replicate_true (p : ℕ) : wordPhi1 (List.replicate p true) = 0 := by
  induction p with
  | zero => simp
  | succ p ih => rw [List.replicate_succ, wordPhi1_cons_true, ih]

private lemma wordEps1_replicate_false (q : ℕ) : wordEps1 (List.replicate q false) = 0 := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.replicate_succ, wordEps1_cons_false, ih]

private lemma wordPhi1_replicate_false (q : ℕ) : wordPhi1 (List.replicate q false) = q := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.replicate_succ, wordPhi1_cons_false, wordEps1_replicate_false, ih]

/-- Removing all adjacent `01` pairs preserves $\varepsilon_1$. -/
@[simp] theorem wordEps1_reduceZeroOne (w : List Bool) :
    wordEps1 (reduceZeroOne w) = wordEps1 w := by
  rw [reduceZeroOne_eq_replicate, wordEps1_append, wordEps1_replicate_true,
    wordPhi1_replicate_true, wordEps1_replicate_false, Nat.sub_zero, add_zero]

/-- Removing all adjacent `01` pairs preserves `pathWalkEps1`. -/
theorem pathWalkEps1_reduceZeroOne (w : List Bool) :
    pathWalkEps1 (reduceZeroOne w) = pathWalkEps1 w := by
  rw [pathWalkEps1_eq_wordEps1, pathWalkEps1_eq_wordEps1, wordEps1_reduceZeroOne]

private lemma wordEps1_replicate_true_append_false_append (p q : ℕ) (w : List Bool) :
    wordEps1 (List.replicate p true ++ List.replicate q false ++ w) = p + (wordEps1 w - q) := by
  rw [List.append_assoc, wordEps1_append, wordEps1_replicate_true, wordPhi1_replicate_true,
    Nat.sub_zero, wordEps1_append, wordEps1_replicate_false, wordPhi1_replicate_false, zero_add]

private def pairsGap (n s t : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  (Finset.range (ps.length + 1)).sup fun i ↦
    (if h : i < ps.length then ps[i].2 else n) - t -
      (if h : 0 < i then ps[i - 1]!.1 + 1 - s else 0)

private lemma sup_range_sub (m : ℕ) (f : ℕ → ℕ) (W : ℕ) :
    ((Finset.range (m + 1)).sup f) - W = (Finset.range (m + 1)).sup fun k ↦ f k - W := by
  refine le_antisymm ?_ (Finset.sup_le fun k hk ↦ Nat.sub_le_sub_right (Finset.le_sup hk) W)
  have hle : (Finset.range (m + 1)).sup f ≤
      ((Finset.range (m + 1)).sup fun k ↦ f k - W) + W :=
    Finset.sup_le fun k hk ↦ by have := Finset.le_sup (f := fun k ↦ f k - W) hk; omega
  omega

private lemma add_sup_range (c m : ℕ) (f : ℕ → ℕ) :
    c + (Finset.range (m + 1)).sup f = (Finset.range (m + 1)).sup fun k ↦ c + f k := by
  refine le_antisymm ?_ (Finset.sup_le fun k hk ↦ Nat.add_le_add_left (Finset.le_sup hk) c)
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup _
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ f
  rw [hk₀_eq]; exact Finset.le_sup (f := fun k ↦ c + f k) hk₀

private lemma max_sup_range (c m : ℕ) (f : ℕ → ℕ) :
    max c ((Finset.range (m + 1)).sup f) = (Finset.range (m + 1)).sup fun k ↦ max c (f k) := by
  refine le_antisymm (max_le ?_ (Finset.sup_le fun k hk ↦ le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun k ↦ max c (f k)) hk)))
    (Finset.sup_le fun k hk ↦ max_le (le_max_left _ _)
      (le_trans (Finset.le_sup hk) (le_max_right _ _)))
  exact le_trans (le_max_left c (f 0))
    (Finset.le_sup (f := fun k ↦ max c (f k)) (Finset.mem_range.mpr (Nat.succ_pos m)))

private lemma sup_range_succ_eq_max (m : ℕ) (f : ℕ → ℕ) :
    (Finset.range (m + 1)).sup f = max (f 0) ((Finset.range m).sup fun k ↦ f (k + 1)) := by
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (max_le ?_ (Finset.sup_le fun k hk ↦ ?_))
  · rw [Finset.mem_range] at hi
    rcases i with _ | i
    · exact le_max_left _ _
    · exact le_trans
        (Finset.le_sup (f := fun k ↦ f (k + 1)) (Finset.mem_range.mpr (by omega)))
        (le_max_right _ _)
  · exact Finset.le_sup (Finset.mem_range.mpr (Nat.succ_pos m))
  · rw [Finset.mem_range] at hk
    exact Finset.le_sup (Finset.mem_range.mpr (by omega))

private lemma wordEps1_frobeniusPairsToWordAux {n m : ℕ} :
    ∀ {s t : ℕ} {ps : List (ℕ × ℕ)}, ValidPairs n m s t ps →
      wordEps1 (frobeniusPairsToWordAux n m s t ps) = pairsGap n s t ps
  | s, t, [], _ => by
    rw [frobeniusPairsToWordAux_nil, wordEps1_append, wordEps1_replicate_true,
      wordPhi1_replicate_true, wordEps1_replicate_false]
    simp [pairsGap]
  | s, t, (a, b) :: rest, ⟨hsa, htb, ham, hbn, hrest⟩ => by
    have ih := wordEps1_frobeniusPairsToWordAux (validPairs_mono_t (Nat.le_succ b) hrest)
    rw [frobeniusPairsToWordAux_cons, wordEps1_replicate_true_append_false_append, ih,
      show b - t + (pairsGap n (a + 1) b rest - (a + 1 - s)) =
        max (b - t) ((b - t) + pairsGap n (a + 1) b rest - (a + 1 - s)) by omega,
      pairsGap, add_sup_range, sup_range_sub, max_sup_range]
    have hbnd := (validPairs_bounds hrest).1
    have hterm : ∀ k ∈ Finset.range (rest.length + 1),
        max (b - t) ((b - t) + ((if h : k < rest.length then rest[k].2 else n) - b -
          (if h : 0 < k then rest[k - 1]!.1 + 1 - (a + 1) else 0)) - (a + 1 - s)) =
        max (b - t) ((if h : k + 1 < ((a, b) :: rest).length then
            ((a, b) :: rest)[k + 1].2 else n) -
          t - (if h : 0 < k + 1 then ((a, b) :: rest)[k + 1 - 1]!.1 + 1 - s else 0)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show ∀ X Z, max (b - t) (b - t + (X - Z) - (a + 1 - s)) =
          max (b - t) (b - t + X - (Z + (a + 1 - s))) by intro; omega]
      have hY : b ≤ if h : k < rest.length then rest[k].2 else n := by
        split_ifs with hk'
        · exact Nat.le_of_succ_le (hbnd _ (List.getElem_mem hk')).2.2.1
        · exact hbn.le
      have hY_eq : (if h : k + 1 < ((a, b) :: rest).length then
            ((a, b) :: rest)[k + 1].2 else n) =
          if h : k < rest.length then rest[k].2 else n := by
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        split_ifs <;> rfl
      rw [hY_eq, show b - t + ((if h : k < rest.length then rest[k].2 else n) - b) =
        (if h : k < rest.length then rest[k].2 else n) - t by omega]
      rcases k with _ | k
      · simp
      · have hX : a + 1 ≤ rest[k].1 := (hbnd _ (List.getElem_mem (by omega))).1
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_lt_succ, ↓reduceDIte,
          getElem!_pos rest k (by omega),
          getElem!_pos ((a, b) :: rest) (k + 1) (by simp only [List.length_cons]; omega),
          List.getElem_cons_succ]
        rw [show rest[k].1 - a + (a + 1 - s) = rest[k].1 + 1 - s by omega]
    have hsup1 : ((Finset.range (rest.length + 1)).sup fun k ↦
        max (b - t) ((b - t) + ((if h : k < rest.length then rest[k].2 else n) - b -
          (if h : 0 < k then rest[k - 1]!.1 + 1 - (a + 1) else 0)) - (a + 1 - s))) =
        (Finset.range (rest.length + 1)).sup fun k ↦
          max (b - t) ((if h : k + 1 < ((a, b) :: rest).length then ((a, b) :: rest)[k + 1].2
            else n) - t -
            (if h : 0 < k + 1 then ((a, b) :: rest)[k + 1 - 1]!.1 + 1 - s else 0)) :=
      Finset.sup_congr rfl hterm
    have h0 : ((if h : 0 < ((a, b) :: rest).length then ((a, b) :: rest)[0].2 else n) - t -
        if h : 0 < 0 then ((a, b) :: rest)[0 - 1]!.1 + 1 - s else 0) = b - t := by simp
    have hrng : Finset.range ((a, b) :: rest).length = Finset.range (rest.length + 1) := by simp
    rw [hsup1, ← max_sup_range]
    conv_rhs => rw [pairsGap, sup_range_succ_eq_max, h0, hrng]

/-- Evaluates $\varepsilon_1(\mathcal{F}(R))$ as `frobeniusRankGap n R` (`max_{0 ≤ i ≤ d} (y_i -
x_{i+1}) - 1`). -/
theorem wordEps1_diagToBitString {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) :
    wordEps1 (diagToBitString n m R) = frobeniusRankGap n R := by
  rw [diagToBitString_def, frobeniusPairsToWord_def,
    wordEps1_frobeniusPairsToWordAux (validPairs_frobeniusPairs hn hm),
    pairsGap, frobeniusPairs_eq_ofFn, frobeniusRankGap_def]
  set d := R.durfee
  let ps : List (ℕ × ℕ) := List.ofFn fun k : Fin d ↦
    (R.frobeniusArm (d - 1 - k.1), R.frobeniusLeg (d - 1 - k.1))
  have hlen : ps.length = d := List.length_ofFn
  have hget (k : ℕ) (hk : k < d) : ps[k]'(by rw [hlen]; exact hk) =
      (R.frobeniusArm (d - 1 - k), R.frobeniusLeg (d - 1 - k)) := by simp [ps]
  have hget! (k : ℕ) (hk : k < d) :
      ps[k]! = (R.frobeniusArm (d - 1 - k), R.frobeniusLeg (d - 1 - k)) := by
    rw [getElem!_pos ps k (by rw [hlen]; exact hk), hget k hk]
  let F (j : ℕ) : ℕ :=
    (if h : j < ps.length then ps[j].2 else n) - 0 -
      if h : 0 < j then ps[j - 1]!.1 + 1 - 0 else 0
  let G (i : ℕ) : ℕ :=
    (if i = 0 then n else R.frobeniusLeg (i - 1)) -
      if i < d then R.frobeniusArm i + 1 else 0
  change (Finset.range (ps.length + 1)).sup F = (Finset.range (d + 1)).sup G
  have hFG : ∀ j < d + 1, F j = G (d - j) := fun j hj ↦ by
    dsimp only [F, G]
    rcases eq_or_ne j 0 with rfl | hj0
    · rcases eq_or_ne d 0 with hd0 | hdpos
      · simp [hlen, hd0]
      · split_ifs <;> try omega
        rw [hget 0 (Nat.pos_of_ne_zero hdpos)]; simp
    · rcases lt_or_ge j d with hjd | hjd
      · have hjd' : j < ps.length := by rw [hlen]; exact hjd
        split_ifs <;> try omega
        rw [hget j hjd, hget! (j - 1) (by omega)]
        simp only [Nat.sub_zero, show d - 1 - j = d - j - 1 by omega,
          show d - 1 - (j - 1) = d - j by omega]
      · have hjeq : j = d := by omega
        rw [hjeq]
        rcases eq_or_ne d 0 with hd0 | hdpos
        · omega
        · split_ifs <;> try omega
          rw [hget! (d - 1) (by omega)]
          simp only [Nat.sub_zero, Nat.sub_self, show d - 1 - (d - 1) = 0 by omega]
  rw [hlen]
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hj; rw [hFG j hj]
    exact Finset.le_sup (Finset.mem_range.mpr (by omega))
  · rw [Finset.mem_range] at hi; have heq := hFG (d - i) (by omega)
    rw [show d - (d - i) = i by omega] at heq; rw [← heq]
    exact Finset.le_sup (Finset.mem_range.mpr (by omega))

theorem pathWalkEps1_diagToBitString {n m : ℕ} {R : YoungDiagram}
    (hn : R.colLen 0 ≤ n) (hm : R.rowLen 0 ≤ m) :
    pathWalkEps1 (diagToBitString n m R) = frobeniusRankGap n R := by
  rw [pathWalkEps1_eq_wordEps1, wordEps1_diagToBitString hn hm]

/-- Weight-difference identity on bit strings:
$\varphi_1(w) - \varepsilon_1(w) = \#\{0 \text{ in } w\} - \#\{1 \text{ in } w\}$. -/
theorem wordPhi1_sub_wordEps1 (w : List Bool) :
    (wordPhi1 w : ℤ) - wordEps1 w = (w.count false : ℤ) - w.count true := by
  induction w with
  | nil => simp
  | cons x u ih =>
    cases x with
    | true => simp; omega
    | false =>
      rw [wordPhi1_cons_false, wordEps1_cons_false]
      cases h : wordEps1 u with
      | zero => simp [h] at ih ⊢; omega
      | succ k => simp [h] at ih ⊢; omega

/-- For a balanced word in $\mathcal{H}(2n + a, n)$, $\varphi_1(w) = \varepsilon_1(w) + a$. -/
theorem wordPhi1_eq_wordEps1_add_of_balanced {n a : ℕ} {w : List Bool}
    (hT : w.count true = n) (hF : w.count false = n + a) :
    wordPhi1 w = wordEps1 w + a := by
  have h := wordPhi1_sub_wordEps1 w; omega

/-! ### 4. Bit Strings $p'_{R_a}(\lambda)$, $\tilde{p}'_{R_a}(\lambda)$, and $p_{R_a}(\lambda)$ -/

/-- The intermediate bit string $p'_{R_a}(\lambda) = \mathcal{F}(R_a(\lambda))$. -/
def pPrimeRWord (a : Fin 2) (μ : YoungDiagram) : List Bool :=
  diagToBitString (durfeeRect a μ) (durfeeRect a μ + a.val) (residualDiag a μ)

theorem pPrimeRWord_def (a : Fin 2) (μ : YoungDiagram) :
    pPrimeRWord a μ =
      diagToBitString (durfeeRect a μ) (durfeeRect a μ + a.val) (residualDiag a μ) := (rfl)

@[simp] theorem pPrimeRWord_count_true (a : Fin 2) (μ : YoungDiagram) :
    (pPrimeRWord a μ).count true = durfeeRect a μ :=
  diagToBitString_count_true (residualDiag_colLen_le a μ) (residualDiag_rowLen_le a μ)

@[simp] theorem pPrimeRWord_count_false (a : Fin 2) (μ : YoungDiagram) :
    (pPrimeRWord a μ).count false = durfeeRect a μ + a.val :=
  diagToBitString_count_false (residualDiag_colLen_le a μ) (residualDiag_rowLen_le a μ)

@[simp] theorem pPrimeRWord_length (a : Fin 2) (μ : YoungDiagram) :
    (pPrimeRWord a μ).length = 2 * durfeeRect a μ + a.val := by
  rw [← count_true_add_count_false, pPrimeRWord_count_true, pPrimeRWord_count_false]; omega

theorem pPrimeRWord_length_mod_two (a : Fin 2) (μ : YoungDiagram) :
    (pPrimeRWord a μ).length % 2 = a.val := by
  rw [pPrimeRWord_length]; have := a.isLt; omega

@[simp] theorem wordEps1_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    wordEps1 (pPrimeRWord a μ) = fStat a μ := by
  rw [pPrimeRWord_def, wordEps1_diagToBitString (residualDiag_colLen_le a μ)
    (residualDiag_rowLen_le a μ), ← fStat_eq_frobeniusRankGap]

@[simp] theorem wordPhi1_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    wordPhi1 (pPrimeRWord a μ) = fStat a μ + a.val := by
  rw [wordPhi1_eq_wordEps1_add_of_balanced (pPrimeRWord_count_true a μ)
    (pPrimeRWord_count_false a μ), wordEps1_pPrimeRWord]

@[simp] theorem rightEnergy_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    rightEnergy (pPrimeRWord a μ) = (residualDiag a μ).card :=
  rightEnergy_diagToBitString (residualDiag_colLen_le a μ) (residualDiag_rowLen_le a μ)

@[simp] theorem numZeroOne_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    numZeroOne (pPrimeRWord a μ) = (residualDiag a μ).durfee :=
  numZeroOne_diagToBitString (residualDiag_colLen_le a μ) (residualDiag_rowLen_le a μ)

/-- Reduced form $\tilde{p}'_{R_a}(\lambda) = 1^{f^{(a)}(\mu)} 0^{f^{(a)}(\mu) + a}$ obtained by
canceling all adjacent `01` pairs in $p'_{R_a}(\lambda)$. -/
theorem reduceZeroOne_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    reduceZeroOne (pPrimeRWord a μ) =
      List.replicate (fStat a μ) true ++ List.replicate (fStat a μ + a.val) false := by
  rw [reduceZeroOne_eq_replicate, wordEps1_pPrimeRWord, wordPhi1_pPrimeRWord]

section

open TauCeti NormalCrystal

/-- Iterated crystal raising operator $\tilde{e}_1^n$ on bit words. -/
def wordE1Iter : ℕ → List Bool → Option (List Bool)
  | 0, w => some w
  | n + 1, w => (wordE1 w).bind (wordE1Iter n)

theorem wordE1Iter_zero (w : List Bool) : wordE1Iter 0 w = some w := (rfl)

theorem wordE1Iter_succ (n : ℕ) (w : List Bool) :
    wordE1Iter (n + 1) w = (wordE1 w).bind (wordE1Iter n) := (rfl)

/-- Bridge lemma identifying `wordE1Iter` with `NormalCrystal.eIter` on
`typeAOneStdCrystal.wordCrystal`. -/
@[simp] theorem wordE1Iter_eq_eIter (n : ℕ) (w : List Bool) :
    wordE1Iter n w = typeAOneStdCrystal.wordCrystal.eIter sl2SimpleNode n w := by
  induction n generalizing w with
  | zero => rw [wordE1Iter_zero, eIter_zero]
  | succ n ih =>
    rw [wordE1Iter_succ, eIter_succ, wordE1_def]
    cases typeAOneStdCrystal.wordCrystal.e sl2SimpleNode w with
    | none => rfl | some u => exact ih u

theorem wordE1Iter_one (w : List Bool) : wordE1Iter 1 w = wordE1 w := by simp [wordE1_def]

theorem isSome_wordE1Iter_iff {n : ℕ} {w : List Bool} :
    (wordE1Iter n w).isSome ↔ n ≤ wordEps1 w := by
  rw [wordE1Iter_eq_eIter, wordEps1_def]; exact isSome_eIter_iff _

theorem length_of_wordE1Iter_eq_some :
    ∀ {n : ℕ} {w w' : List Bool}, wordE1Iter n w = some w' → w'.length = w.length
  | 0, _, _, h => by simp only [wordE1Iter_zero, Option.some.injEq] at h; rw [h]
  | n + 1, w, w', h => by
    rw [wordE1Iter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hu'⟩ := h
    exact (length_of_wordE1Iter_eq_some hu').trans (length_of_wordE1_eq_some hu)

theorem wordEps1_of_wordE1Iter_eq_some {n : ℕ} {w w' : List Bool}
    (h : wordE1Iter n w = some w') : wordEps1 w' + n = wordEps1 w := by
  rw [wordE1Iter_eq_eIter] at h; simpa [wordEps1_def] using ε_of_eIter_eq_some _ h

theorem wordPhi1_of_wordE1Iter_eq_some {n : ℕ} {w w' : List Bool}
    (h : wordE1Iter n w = some w') : wordPhi1 w' = wordPhi1 w + n := by
  rw [wordE1Iter_eq_eIter] at h; simpa [wordPhi1_def] using φ_of_eIter_eq_some _ h

end

theorem rightEnergy_of_wordE1Iter_eq_some :
    ∀ {n : ℕ} {w w' : List Bool}, wordE1Iter n w = some w' → rightEnergy w' = rightEnergy w
  | 0, _, _, h => by simp only [wordE1Iter_zero, Option.some.injEq] at h; rw [h]
  | n + 1, w, w', h => by
    rw [wordE1Iter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hu'⟩ := h
    exact (rightEnergy_of_wordE1Iter_eq_some hu').trans (rightEnergy_of_wordE1_eq_some hu)

theorem numZeroOne_of_wordE1Iter_eq_some :
    ∀ {n : ℕ} {w w' : List Bool}, wordE1Iter n w = some w' → numZeroOne w' = numZeroOne w
  | 0, _, _, h => by simp only [wordE1Iter_zero, Option.some.injEq] at h; rw [h]
  | n + 1, w, w', h => by
    rw [wordE1Iter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hu'⟩ := h
    exact (numZeroOne_of_wordE1Iter_eq_some hu').trans (numZeroOne_of_wordE1_eq_some hu)

/-- The $\tilde{f}_1$-highest-weight bit string $p_{R_a}(\lambda) = \tilde{e}_1^{f^{(a)}(\lambda)}
p'_{R_a}(\lambda)$. -/
def pRWord (a : Fin 2) (μ : YoungDiagram) : List Bool :=
  (wordE1Iter (fStat a μ) (pPrimeRWord a μ)).getD []

theorem pRWord_def (a : Fin 2) (μ : YoungDiagram) :
    pRWord a μ = (wordE1Iter (fStat a μ) (pPrimeRWord a μ)).getD [] := (rfl)

theorem wordE1Iter_fStat_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    wordE1Iter (fStat a μ) (pPrimeRWord a μ) = some (pRWord a μ) := by
  have hsome : (wordE1Iter (fStat a μ) (pPrimeRWord a μ)).isSome :=
    isSome_wordE1Iter_iff.mpr (by rw [wordEps1_pPrimeRWord])
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  rw [pRWord_def, hw]; rfl

theorem wordIsF1Highest_pRWord (a : Fin 2) (μ : YoungDiagram) :
    wordIsF1Highest (pRWord a μ) := by
  rw [wordIsF1Highest_iff_wordEps1_eq_zero]
  have h := wordEps1_of_wordE1Iter_eq_some (wordE1Iter_fStat_pPrimeRWord a μ)
  rw [wordEps1_pPrimeRWord] at h; omega

@[simp] theorem wordEps1_pRWord (a : Fin 2) (μ : YoungDiagram) : wordEps1 (pRWord a μ) = 0 :=
  (wordIsF1Highest_iff_wordEps1_eq_zero _).mp (wordIsF1Highest_pRWord a μ)

@[simp] theorem pRWord_length (a : Fin 2) (μ : YoungDiagram) :
    (pRWord a μ).length = 2 * durfeeRect a μ + a.val := by
  rw [length_of_wordE1Iter_eq_some (wordE1Iter_fStat_pPrimeRWord a μ), pPrimeRWord_length]

theorem pRWord_length_mod_two (a : Fin 2) (μ : YoungDiagram) :
    (pRWord a μ).length % 2 = a.val := by
  rw [pRWord_length]; have := a.isLt; omega

@[simp] theorem wordPhi1_pRWord (a : Fin 2) (μ : YoungDiagram) :
    wordPhi1 (pRWord a μ) = 2 * fStat a μ + a.val := by
  rw [wordPhi1_of_wordE1Iter_eq_some (wordE1Iter_fStat_pPrimeRWord a μ),
    wordPhi1_pPrimeRWord]; omega

@[simp] theorem rightEnergy_pRWord (a : Fin 2) (μ : YoungDiagram) :
    rightEnergy (pRWord a μ) = (residualDiag a μ).card := by
  rw [rightEnergy_of_wordE1Iter_eq_some (wordE1Iter_fStat_pPrimeRWord a μ), rightEnergy_pPrimeRWord]

@[simp] theorem numZeroOne_pRWord (a : Fin 2) (μ : YoungDiagram) :
    numZeroOne (pRWord a μ) = (residualDiag a μ).durfee := by
  rw [numZeroOne_of_wordE1Iter_eq_some (wordE1Iter_fStat_pPrimeRWord a μ), numZeroOne_pPrimeRWord]

/-- Reduced form of $p_{R_a}(\lambda)$ consisting solely of $2 f^{(a)}(\mu) + a$ zeros. -/
theorem reduceZeroOne_pRWord (a : Fin 2) (μ : YoungDiagram) :
    reduceZeroOne (pRWord a μ) = List.replicate (2 * fStat a μ + a.val) false := by
  rw [reduceZeroOne_eq_replicate, wordEps1_pRWord, wordPhi1_pRWord, List.replicate_zero,
    List.nil_append]

/-- Representation dimension of the irreducible $\mathfrak{sl}_2$-module generated by
$p_{R_a}(\lambda)$: $2 f^{(a)}(\mu) + a + 1$ (`2r + 1` for `a = 0`, `2r' + 2` for `a = 1`). -/
theorem repDim_ofWord_pRWord (a : Fin 2) (μ : YoungDiagram) :
    repDim (ofWord a (pRWord a μ) (pRWord_length_mod_two a μ)) = 2 * fStat a μ + a.val + 1 := by
  rw [repDim_ofWord, wordEps1_pRWord, wordPhi1_pRWord, zero_add]

theorem repDim_ofWord_pPrimeRWord (a : Fin 2) (μ : YoungDiagram) :
    repDim (ofWord a (pPrimeRWord a μ) (pPrimeRWord_length_mod_two a μ)) =
      2 * fStat a μ + a.val + 1 := by
  rw [repDim_ofWord, wordEps1_pPrimeRWord, wordPhi1_pPrimeRWord]
  omega

theorem wordEps1_pPrimeRWord_zero (μ : YoungDiagram) : wordEps1 (pPrimeRWord 0 μ) = sqrank μ := by
  rw [wordEps1_pPrimeRWord, sqrank_def]

theorem wordEps1_pPrimeRWord_one (μ : YoungDiagram) : wordEps1 (pPrimeRWord 1 μ) = rerank μ := by
  rw [wordEps1_pPrimeRWord, rerank_def]

private theorem rowLen_ofRowLensFin_lt' {n : ℕ} {f : Fin n → ℕ} {hf : Antitone f} {i : ℕ}
    (hi : i < n) : (ofRowLensFin f hf).rowLen i = f ⟨i, hi⟩ := rowLen_ofRowLensFin f hf ⟨i, hi⟩

private def diag3' (a b c : ℕ) (hab : b ≤ a := by decide) (hbc : c ≤ b := by decide) :
    YoungDiagram :=
  ofRowLensFin ![a, b, c] (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp [hab, hbc])

private theorem rowLen_diag3'_lt {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} {i : ℕ} (hi : i < 3) :
    (diag3' a b c hab hbc).rowLen i = ![a, b, c] ⟨i, hi⟩ := rowLen_ofRowLensFin_lt' hi

private theorem rowLen_diag3'_ge {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} {i : ℕ} (hi : 3 ≤ i) :
    (diag3' a b c hab hbc).rowLen i = 0 := rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private theorem stripStep_diag3' {W a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (hW : 1 ≤ W := by decide)
    (hrow : W ≤ a₀ := by decide) (ha₁ : a₁ ≤ a₀ := by decide) (ha₂ : a₂ ≤ a₁ := by decide)
    (hb₁ : b₁ ≤ b₀ := by decide) (hb₂ : b₂ ≤ b₁ := by decide)
    (heq : ∀ i : Fin 3,
      let c := (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card
      (if i.val + 1 < c then ![a₀, a₁, a₂] ⟨min (i.val + 1) 2, by omega⟩ - 1
       else if i.val + 1 = c then a₀ - W else ![a₀, a₁, a₂] i) = ![b₀, b₁, b₂] i := by decide) :
    stripStep W (diag3' a₀ a₁ a₂ ha₁ ha₂) = diag3' b₀ b₁ b₂ hb₁ hb₂ := by
  set d := diag3' a₀ a₁ a₂ ha₁ ha₂
  have hle : W ≤ d.rowLen 0 := by rw [rowLen_diag3'_lt (by decide)]; exact hrow
  have hc : d.colLen (a₀ - W) =
      (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card := by
    change (ofRowLensFin ![a₀, a₁, a₂] _).colLen _ = _; exact colLen_ofRowLensFin _ _ _
  have hcc : (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card ≤ 3 :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [stripStep_of_le hle]; refine rowLen_injective (funext fun i ↦ ?_)
  have hx : (0, d.rowLen 0 - W) ∈ d := mem_iff_lt_rowLen.mpr (by omega)
  rw [rowLen_removeRimHook hx, removeRimHookRowLen_def]
  have hd0 : d.rowLen 0 = a₀ := by rw [rowLen_diag3'_lt (by decide)]; rfl
  rw [hd0, hc, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt_zero i))]
  rcases lt_or_ge i 3 with hi | hi
  · have hstep := heq ⟨i, hi⟩; dsimp only at hstep
    rw [rowLen_diag3'_lt hi, rowLen_diag3'_lt hi, ← hstep]
    split_ifs <;> [rw [rowLen_diag3'_lt (by omega : i + 1 < 3)]; rfl; rfl]
    congr 2; ext; dsimp; omega
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      rowLen_diag3'_ge hi, rowLen_diag3'_ge hi]

private theorem stripRimHooks_step3' {W : ℕ} {d₁ d₂ : YoungDiagram} (hW : 1 ≤ W := by decide)
    (hrow : W ≤ d₁.rowLen 0 := by rw [rowLen_diag3'_lt (by decide)]; decide)
    (hstep : stripStep W d₁ = d₂) : (stripRimHooks W d₁).1 = (stripRimHooks W d₂).1 := by
  rw [stripRimHooks_of_le hW hrow, hstep]

private theorem durfeeRect_eq3' {a : Fin 2} {μ : YoungDiagram}
    (hhi : μ.rowLen 3 ≤ 3 + a.val) (hlo : 2 + a.val < μ.rowLen 2) : durfeeRect a μ = 3 :=
  le_antisymm (by rw [← not_lt, lt_durfeeRect_iff, mem_iff_lt_rowLen]; omega)
    (by have := lt_durfeeRect_iff.mpr (mem_iff_lt_rowLen.mpr hlo); omega)

/-- Explicit verification of `pPrimeRWord`, `reduceZeroOne`, `pRWord`, `rightEnergy`, and
`repDim` on $\lambda = (15, 10, 6, 3, 2, 1, 1)$. -/
theorem witness_example_R_a :
    let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    pPrimeRWord 0 μ = [true, false, true, false, false, true] ∧
    pPrimeRWord 1 μ = [true, true, true, false, false, false, false] ∧
    reduceZeroOne (pPrimeRWord 0 μ) = [true, false] ∧
    reduceZeroOne (pPrimeRWord 1 μ) = [true, true, true, false, false, false, false] ∧
    pRWord 0 μ = [false, false, true, false, false, true] ∧
    pRWord 1 μ = [false, false, false, false, false, false, false] ∧
    rightEnergy (pRWord 0 μ) = 7 ∧ rightEnergy (pPrimeRWord 0 μ) = 7 ∧
    (residualDiag 0 μ).card = 7 ∧
    rightEnergy (pRWord 1 μ) = 0 ∧ rightEnergy (pPrimeRWord 1 μ) = 0 ∧
    (residualDiag 1 μ).card = 0 ∧
    repDim (ofWord 0 (pRWord 0 μ) (pRWord_length_mod_two 0 μ)) = 3 ∧
    repDim (ofWord 1 (pRWord 1 μ) (pRWord_length_mod_two 1 μ)) = 8 := by
  let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hr {i : ℕ} (hi : i < 7) : μ.rowLen i = ![15, 10, 6, 3, 2, 1, 1] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin_lt' hi
  have hd0 : durfeeRect 0 μ = 3 := durfeeRect_eq3'
    (by rw [hr (by decide)]; decide) (by rw [hr (by decide)]; decide)
  have hd1 : durfeeRect 1 μ = 3 := durfeeRect_eq3'
    (by rw [hr (by decide)]; decide) (by rw [hr (by decide)]; decide)
  have hwing (a : Fin 2) {b₀ b₁ b₂ : ℕ} (h12 : b₁ ≤ b₀) (h23 : b₂ ≤ b₁)
      (hb₀ : μ.rowLen 0 - (3 + a.val) = b₀) (hb₁ : μ.rowLen 1 - (3 + a.val) = b₁)
      (hb₂ : μ.rowLen 2 - (3 + a.val) = b₂) : wing a μ = diag3' b₀ b₁ b₂ h12 h23 := by
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_wing, show durfeeRect a μ = 3 by fin_cases a <;> assumption]
    rcases i with _ | _ | _ | i
    · rw [rowLen_diag3'_lt (by decide)]; exact hb₀
    · rw [rowLen_diag3'_lt (by decide)]; exact hb₁
    · rw [rowLen_diag3'_lt (by decide)]; exact hb₂
    · rw [ite_eq_right_iff.mpr (by omega), rowLen_diag3'_ge (by omega)]
  have hw0 : wing 0 μ = diag3' 12 7 3 :=
    hwing 0 (by decide) (by decide) (by rw [hr (by decide)]; rfl)
      (by rw [hr (by decide)]; rfl) (by rw [hr (by decide)]; rfl)
  have hw1 : wing 1 μ = diag3' 11 6 2 :=
    hwing 1 (by decide) (by decide) (by rw [hr (by decide)]; rfl)
      (by rw [hr (by decide)]; rfl) (by rw [hr (by decide)]; rfl)
  have hres0 : residualDiag 0 μ = diag3' 3 2 2 := by
    rw [residualDiag_def, hd0, hw0,
      stripRimHooks_step3' (hstep := stripStep_diag3' (b₀ := 8) (b₁ := 7) (b₂ := 3)),
      stripRimHooks_step3' (hstep := stripStep_diag3' (b₀ := 6) (b₁ := 4) (b₂ := 3)),
      stripRimHooks_step3' (hstep := stripStep_diag3' (b₀ := 3) (b₁ := 2) (b₂ := 2)),
      stripRimHooks_of_lt (by rw [rowLen_diag3'_lt (by decide)]; decide)]
  have hbot0 : diag3' 0 0 0 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_bot]; rcases i with _ | _ | _ | i
    · rw [rowLen_diag3'_lt (by decide)]; rfl
    · rw [rowLen_diag3'_lt (by decide)]; rfl
    · rw [rowLen_diag3'_lt (by decide)]; rfl
    · exact rowLen_diag3'_ge (by omega))
  have hres1 : residualDiag 1 μ = ⊥ := by
    rw [residualDiag_def, hd1, hw1,
      stripRimHooks_step3' (hstep := stripStep_diag3' (b₀ := 6) (b₁ := 6) (b₂ := 2)),
      stripRimHooks_step3' (hstep := stripStep_diag3' (b₀ := 5) (b₁ := 1) (b₂ := 1)),
      stripRimHooks_step3' (hstep := stripStep_diag3' (b₀ := 0) (b₁ := 0) (b₂ := 0)),
      hbot0, stripRimHooks_bot]
  have hR0_dur : (diag3' 3 2 2).durfee = 2 := by
    rw [← durfeeRect_zero]; refine le_antisymm
      (by rw [← not_lt, lt_durfeeRect_iff, mem_iff_lt_rowLen, rowLen_diag3'_lt (by decide)]
          decide)
      (by have := lt_durfeeRect_iff (a := 0).mpr (mem_iff_lt_rowLen.mpr
            (by rw [rowLen_diag3'_lt (by decide)]; decide : 1 + 0 < (diag3' 3 2 2).rowLen 1))
          omega)
  have hR0_pairs : frobeniusPairs (residualDiag 0 μ) = [(0, 1), (2, 2)] := by
    rw [hres0, frobeniusPairs_eq_ofFn, hR0_dur]
    have ha0 : (diag3' 3 2 2).frobeniusArm 0 = 2 := by
      rw [frobeniusArm_eq_rowLen_sub, rowLen_diag3'_lt (by decide)]; rfl
    have ha1 : (diag3' 3 2 2).frobeniusArm 1 = 0 := by
      rw [frobeniusArm_eq_rowLen_sub, rowLen_diag3'_lt (by decide)]; rfl
    have hl0 : (diag3' 3 2 2).frobeniusLeg 0 = 2 := by
      rw [frobeniusLeg_eq_colLen_sub]; change (ofRowLensFin ![3, 2, 2] _).colLen 0 - 1 - 0 = 2
      rw [colLen_ofRowLensFin]; decide
    have hl1 : (diag3' 3 2 2).frobeniusLeg 1 = 1 := by
      rw [frobeniusLeg_eq_colLen_sub]; change (ofRowLensFin ![3, 2, 2] _).colLen 1 - 1 - 1 = 1
      rw [colLen_ofRowLensFin]; decide
    simp [List.ofFn_succ, ha0, ha1, hl0, hl1]
  have hp0 : pPrimeRWord 0 μ = [true, false, true, false, false, true] := by
    rw [pPrimeRWord_def, diagToBitString_def, frobeniusPairsToWord_def, hd0, hR0_pairs]
    simp only [frobeniusPairsToWordAux_cons, frobeniusPairsToWordAux_nil]; decide
  have hp1 : pPrimeRWord 1 μ = [true, true, true, false, false, false, false] := by
    rw [pPrimeRWord_def, hd1, hres1, diagToBitString_bot]; decide
  have hf0 : fStat 0 μ = 1 := by
    rw [← wordEps1_pPrimeRWord, hp0]
    simp only [wordEps1_cons_true, wordEps1_cons_false, wordEps1_nil]
  have hf1 : fStat 1 μ = 3 := by
    rw [← wordEps1_pPrimeRWord, hp1]
    simp only [wordEps1_cons_true, wordEps1_cons_false, wordEps1_nil]
  have hred0 : reduceZeroOne (pPrimeRWord 0 μ) = [true, false] := by
    rw [hp0]; simp only [reduceZeroOne_cons_true, reduceZeroOne_cons_false, reduceZeroOne_nil]
  have hred1 : reduceZeroOne (pPrimeRWord 1 μ) =
      [true, true, true, false, false, false, false] := by
    rw [hp1]; simp only [reduceZeroOne_cons_true, reduceZeroOne_cons_false, reduceZeroOne_nil]
  have hpR0 : pRWord 0 μ = [false, false, true, false, false, true] := by
    rw [pRWord_def, hf0, hp0, wordE1Iter_one, wordE1_cons_true]; simp
  have hpR1 : pRWord 1 μ = [false, false, false, false, false, false, false] := by
    have he1 : wordE1 [true, true, true, false, false, false, false] =
        some [true, true, false, false, false, false, false] := by
      simp [wordE1_cons_true]
    have he2 : wordE1 [true, true, false, false, false, false, false] =
        some [true, false, false, false, false, false, false] := by
      simp [wordE1_cons_true]
    have he3 : wordE1 [true, false, false, false, false, false, false] =
        some [false, false, false, false, false, false, false] := by
      simp [wordE1_cons_true]
    rw [pRWord_def, hf1, hp1, wordE1Iter_succ, he1, Option.bind_some, wordE1Iter_succ, he2,
      Option.bind_some, wordE1Iter_one, he3]
    rfl
  have hc0 : (residualDiag 0 μ).card = 7 := by
    rw [hres0]; change (ofRowLensFin ![3, 2, 2] _).card = 7; rw [card_ofRowLensFin]; decide
  have hc1 : (residualDiag 1 μ).card = 0 := by rw [hres1]; simp
  refine ⟨hp0, hp1, hred0, hred1, hpR0, hpR1, ?_, ?_, hc0, ?_, ?_, hc1, ?_, ?_⟩
  · rw [rightEnergy_pRWord, hc0]
  · rw [rightEnergy_pPrimeRWord, hc0]
  · rw [rightEnergy_pRWord, hc1]
  · rw [rightEnergy_pPrimeRWord, hc1]
  · rw [repDim_ofWord_pRWord, hf0]; decide
  · rw [repDim_ofWord_pRWord, hf1]; decide

end Papers.arxiv_2605_30806
