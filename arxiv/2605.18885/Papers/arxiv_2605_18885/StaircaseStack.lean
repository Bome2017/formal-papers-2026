module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2605_18885.StackComputability

/-!
# Complete Mayergoyz Staircase Stack: Invariants, Realization, and Computability

This module proves the structural invariants, canonical realization, primitive recursiveness, and
discrete time-reparameterization invariance for `staircaseStack`, the complete Preisach staircase
stack retaining any unclosed terminal ascent $(u_n, u_n)$ with weak pair dominance $M_k \ge m_k$:

- **Structural invariants and depth bound**: `staircaseStack_isValid` (nonempty, strictly
  decreasing maxima, strictly increasing minima, weak pair dominance $M_i \ge m_i$, and strict
  $M_i > m_i$ on every non-terminal pair), together with `staircaseStack_length_le`
  ($|\Pi_n^{\mathrm{st}}(u)| \le \lfloor n / 2 \rfloor + 1$).
- **Canonical realizing sequence**: `canonStaircaseList`, `canonStaircaseSeq`, and
  `staircaseStack_canonStaircaseSeq`.
- **Computability and reparameterization invariance**: `primrec_staircaseStack`,
  `computable_staircaseStack`, `primrec_canonStaircaseSeq`, `computable_canonStaircaseSeq`, and
  `staircaseStackFin_comp_monotone_surjective`.
- **Staircase rate-independent classes**: `IsRateIndependentStaircase`,
  `IsInClassRStaircase`, and `IsInClassRRatStaircase`.

## Main declarations

- `Papers.arxiv_2605_18885.staircaseStack_isValid`,
  `Papers.arxiv_2605_18885.staircaseStack_nonempty`,
  `Papers.arxiv_2605_18885.staircaseStack_max_strictAnti`,
  `Papers.arxiv_2605_18885.staircaseStack_min_strictMono`,
  `Papers.arxiv_2605_18885.staircaseStack_pair_le`,
  `Papers.arxiv_2605_18885.staircaseStack_length_le`.
- `Papers.arxiv_2605_18885.canonStaircaseList`, `Papers.arxiv_2605_18885.canonStaircaseSeq`,
  `Papers.arxiv_2605_18885.staircaseStack_canonStaircaseSeq`.
- `Papers.arxiv_2605_18885.primrec_staircaseStack`,
  `Papers.arxiv_2605_18885.computable_staircaseStack`,
  `Papers.arxiv_2605_18885.primrec_canonStaircaseSeq`,
  `Papers.arxiv_2605_18885.computable_canonStaircaseSeq`,
  `Papers.arxiv_2605_18885.staircaseStackFin_comp_monotone_surjective`.
- `Papers.arxiv_2605_18885.IsRateIndependentStaircase`,
  `Papers.arxiv_2605_18885.IsInClassRStaircase`,
  `Papers.arxiv_2605_18885.IsInClassRRatStaircase`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  Section 2.1–2.3, Section 3
  (`\label{prop:suff}` Preisach staircase completion), and Section 4.1 (`M \ge m` index domain).
-/

public section

namespace Papers.arxiv_2605_18885

/-! ### Structural Invariants and Depth Bound for `staircaseStack` -/

section StaircaseInvariants

/-- Every staircase stack produced by `staircaseStack` satisfies `IsValidStaircaseStack`:
nonempty, strictly decreasing maxima, strictly increasing minima, and `m_i ≤ M_i`. -/
theorem staircaseStack_isValid {L : ℕ} (u : GridSeq L) :
    IsValidStaircaseStack (staircaseStack u) := by
  have hinv := topStackInv_runStack u
  have htop :
      finalizeStaircase (runStack u) ≠ [] ∧
      List.Pairwise (fun a b ↦ a.1 < b.1) (finalizeStaircase (runStack u)) ∧
      List.Pairwise (fun a b ↦ a.2 > b.2) (finalizeStaircase (runStack u)) ∧
      ∀ p ∈ finalizeStaircase (runStack u), p.2 ≤ p.1 := by
    rw [finalizeStaircase_def]
    cases hpm : (runStack u).pendingMax with
    | none =>
      dsimp only
      set s' := popWhileMax (runStack u).ePrev (runStack u).topPairs
      have hsuf : s' <:+ (runStack u).topPairs := popWhileMax_suffix _ _
      have hmax_lt : ∀ p ∈ s', (runStack u).ePrev < p.1 :=
        popWhileMax_lt_fst (runStack u).ePrev hinv.max_lt
      have hmin_gt : ∀ p ∈ s', (runStack u).ePrev > p.2 :=
        fun p hp ↦ hinv.none_min_lt hpm p (hsuf.subset hp)
      refine ⟨List.cons_ne_nil _ _,
        List.pairwise_cons.mpr ⟨hmax_lt, hinv.max_lt.sublist hsuf.sublist⟩,
        List.pairwise_cons.mpr ⟨hmin_gt, hinv.min_gt.sublist hsuf.sublist⟩, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp_tail
      · exact le_rfl
      · exact (hinv.pair_lt p (hsuf.subset hp_tail)).le
    | some M =>
      dsimp only
      obtain ⟨hMle, hsuf, hmax_tail, hmin_tail⟩ :=
        popWhileMin_spec M (runStack u).ePrev (runStack u).topPairs
          hinv.max_lt hinv.min_gt (hinv.some_lt_max M hpm)
      refine ⟨List.cons_ne_nil _ _,
        List.pairwise_cons.mpr ⟨hmax_tail, hinv.max_lt.sublist hsuf.sublist⟩,
        List.pairwise_cons.mpr ⟨hmin_tail, hinv.min_gt.sublist hsuf.sublist⟩, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp_tail
      · exact ((hinv.some_ePrev_lt M hpm).trans_le hMle).le
      · exact (hinv.pair_lt p (hsuf.subset hp_tail)).le
  rw [staircaseStack_def, isValidStaircaseStack_iff, List.pairwise_map, List.pairwise_map,
    List.pairwise_reverse, List.pairwise_reverse]
  refine ⟨by simpa using htop.1, htop.2.1, htop.2.2.1,
    fun p hp ↦ htop.2.2.2 p (List.mem_reverse.mp hp)⟩

/-- `staircaseStack u` is always nonempty. -/
theorem staircaseStack_nonempty {L : ℕ} (u : GridSeq L) : staircaseStack u ≠ [] :=
  (staircaseStack_isValid u).1

/-- Maxima in `staircaseStack u` are strictly decreasing from bottom to top. -/
theorem staircaseStack_max_strictAnti {L : ℕ} (u : GridSeq L) :
    List.Pairwise (· > ·) ((staircaseStack u).map Prod.fst) :=
  (staircaseStack_isValid u).2.1

/-- Minima in `staircaseStack u` are strictly increasing from bottom to top. -/
theorem staircaseStack_min_strictMono {L : ℕ} (u : GridSeq L) :
    List.Pairwise (· < ·) ((staircaseStack u).map Prod.snd) :=
  (staircaseStack_isValid u).2.2.1

/-- Every pair `(M_i, m_i)` in `staircaseStack u` satisfies `m_i ≤ M_i`. -/
theorem staircaseStack_pair_le {L : ℕ} (u : GridSeq L) :
    ∀ p ∈ staircaseStack u, p.2 ≤ p.1 :=
  (staircaseStack_isValid u).2.2.2

/-- Every valid staircase stack has no duplicate pairs. -/
lemma IsValidStaircaseStack.nodup {L : ℕ} {s : List (GridPoint L × GridPoint L)}
    (hs : IsValidStaircaseStack s) : s.Nodup :=
  List.Nodup.of_map Prod.fst (hs.2.1.imp ne_of_gt)

/-- Every valid staircase stack has distinct first coordinates. -/
lemma IsValidStaircaseStack.nodup_fst {L : ℕ} {s : List (GridPoint L × GridPoint L)}
    (hs : IsValidStaircaseStack s) : (s.map Prod.fst).Nodup :=
  hs.2.1.imp ne_of_gt

/-- In any valid staircase stack `(M, m) :: q :: rest`, the earlier pair satisfies strict
dominance `m < M` (only the final pair may have equality `M_k = m_k`). -/
lemma IsValidStaircaseStack.head_pair_lt_of_cons {L : ℕ} {M m : GridPoint L}
    {q : GridPoint L × GridPoint L} {rest : List (GridPoint L × GridPoint L)}
    (hs : IsValidStaircaseStack ((M, m) :: q :: rest)) : m < M := by
  have hM : q.1 < M := (List.pairwise_cons.mp hs.2.1).1 q.1 (by simp)
  have hm : m < q.2 := (List.pairwise_cons.mp hs.2.2.1).1 q.2 (by simp)
  have hq : q.2 ≤ q.1 := hs.2.2.2 q (by simp)
  exact hm.trans_le (hq.trans hM.le)

/-- Depth bound: for $u_{0:n} \in \mathcal{G}_L^{n+1}$, `staircaseStack u` has length at most
$\lfloor n / 2 \rfloor + 1$. -/
theorem staircaseStack_length_le {L : ℕ} (u : GridSeq L) :
    (staircaseStack u).length ≤ u.order / 2 + 1 := by
  have hinv := topStackInv_runStack u
  rw [staircaseStack_def, List.length_reverse]
  rcases hpm : (runStack u).pendingMax with _ | M
  · have h0 := hinv.none_len hpm
    have h1 := popWhileMax_length_le (runStack u).ePrev (runStack u).topPairs
    simp only [finalizeStaircase_def, hpm, List.length_cons]
    omega
  · have h0 := hinv.some_len M hpm
    have h1 := popWhileMin_length_le M (runStack u).ePrev (runStack u).topPairs
    simp only [finalizeStaircase_def, hpm, List.length_cons]
    omega

/-- Depth bound for indexed sequences `u : Fin (n + 1) → GridPoint L`. -/
theorem staircaseStackFin_length_le {L n : ℕ} (u : Fin (n + 1) → GridPoint L) :
    (staircaseStackFin u).length ≤ n / 2 + 1 := by
  rw [staircaseStackFin_def]
  simpa using staircaseStack_length_le (GridSeq.ofFn u)

end StaircaseInvariants

/-! ### Canonical Sequence Realization for `staircaseStack` -/

section StaircaseCanonicalRealization

/-- Flattens a staircase stack `[(M_1, m_1), ..., (M_k, m_k)]` into a grid-value list
`[M_1, m_1, ..., M_{k-1}, m_{k-1}, ...]` omitting the duplicate terminal value when `M_k = m_k`. -/
@[expose]
def canonStaircaseList {L : ℕ} : List (GridPoint L × GridPoint L) → List (GridPoint L)
  | [] => []
  | [(M, m)] => if M = m then [M] else [M, m]
  | p :: q :: rest => p.1 :: p.2 :: canonStaircaseList (q :: rest)

/-- `canonStaircaseList` on the empty list is `[]`. -/
@[simp, grind =]
lemma canonStaircaseList_nil {L : ℕ} :
    canonStaircaseList ([] : List (GridPoint L × GridPoint L)) = [] := rfl

/-- `canonStaircaseList` on a singleton pair `[(M, m)]`. -/
@[simp, grind =]
lemma canonStaircaseList_singleton {L : ℕ} (M m : GridPoint L) :
    canonStaircaseList [(M, m)] = if M = m then [M] else [M, m] := rfl

/-- `canonStaircaseList` on a list of length at least 2. -/
@[simp, grind =]
lemma canonStaircaseList_cons_cons {L : ℕ} (p q : GridPoint L × GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    canonStaircaseList (p :: q :: rest) = p.1 :: p.2 :: canonStaircaseList (q :: rest) := rfl

/-- Canonical nonempty grid sequence realizing any valid staircase stack `s`. Returns `[⊥]` on the
invalid empty list `[]`. -/
@[expose]
def canonStaircaseSeq (L : ℕ) : List (GridPoint L × GridPoint L) → GridSeq L
  | [] => ⟨[⊥], List.cons_ne_nil ⊥ []⟩
  | [(M, m)] =>
    if M = m then ⟨[M], List.cons_ne_nil M []⟩
    else ⟨[M, m], List.cons_ne_nil M [m]⟩
  | p :: q :: rest =>
    ⟨p.1 :: p.2 :: canonStaircaseList (q :: rest), List.cons_ne_nil p.1 _⟩

/-- Definitional characterization of `canonStaircaseSeq`. -/
lemma canonStaircaseSeq_def (L : ℕ) (s : List (GridPoint L × GridPoint L)) :
    canonStaircaseSeq L s =
      match s with
      | [] => ⟨[⊥], List.cons_ne_nil ⊥ []⟩
      | [(M, m)] =>
        if M = m then ⟨[M], List.cons_ne_nil M []⟩
        else ⟨[M, m], List.cons_ne_nil M [m]⟩
      | p :: q :: rest =>
        ⟨p.1 :: p.2 :: canonStaircaseList (q :: rest), List.cons_ne_nil p.1 _⟩ := by
  cases s with
  | nil => rfl
  | cons p t => cases t <;> rfl

private lemma isValidStaircaseStack_tail {L : ℕ} {p : GridPoint L × GridPoint L}
    {q : GridPoint L × GridPoint L} {rest : List (GridPoint L × GridPoint L)}
    (hs : IsValidStaircaseStack (p :: q :: rest)) :
    IsValidStaircaseStack (q :: rest) :=
  ⟨List.cons_ne_nil _ _, hs.2.1.tail, hs.2.2.1.tail,
    fun r hr ↦ hs.2.2.2 r (List.mem_cons_of_mem _ hr)⟩

private lemma finalizeStaircase_canonTail {L : ℕ} (M m : GridPoint L)
    (tail acc : List (GridPoint L × GridPoint L))
    (hmM : m < M)
    (hmax : ∀ r ∈ acc, M < r.1)
    (hmin : ∀ r ∈ acc, r.2 < m)
    (hvalid : IsValidStaircaseStack ((M, m) :: tail)) :
    finalizeStaircase ((canonStaircaseList tail).foldl stackStep ⟨acc, some M, m, .down⟩) =
      tail.reverse ++ (M, m) :: acc := by
  induction tail generalizing M m acc with
  | nil =>
    rw [canonStaircaseList_nil, List.foldl_nil, finalizeStaircase_def]
    dsimp only
    rw [popWhileMin_eq_self_of_lt hmin]
    simp
  | cons q rest ih =>
    rcases q with ⟨M', m'⟩
    have hM'ltM : M' < M := (List.pairwise_cons.mp hvalid.2.1).1 M' (by simp)
    have hmltm' : m < m' := (List.pairwise_cons.mp hvalid.2.2.1).1 m' (by simp)
    have hm'leM' : m' ≤ M' := hvalid.2.2.2 (M', m') (by simp)
    have hmM' : m < M' := hm'leM'.trans_lt' hmltm'
    have hstep1 :
        stackStep ⟨acc, some M, m, .down⟩ M' = ⟨(M, m) :: acc, none, M', .up⟩ := by
      have hne : M' ≠ m := ne_of_gt hmM'
      have hnlt : ¬ (M' < m) := not_lt_of_gt hmM'
      rw [stackStep_def]
      simp only [hne, hnlt, ↓reduceIte, popWhileMin_eq_self_of_lt hmin]
    have hmax_acc' : ∀ r ∈ (M, m) :: acc, M' < r.1 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr_acc
      · exact hM'ltM
      · exact hM'ltM.trans (hmax r hr_acc)
    have hmin_acc' : ∀ r ∈ (M, m) :: acc, r.2 < m' := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr_acc
      · exact hmltm'
      · exact (hmin r hr_acc).trans hmltm'
    cases rest with
    | nil =>
      rw [canonStaircaseList_singleton]
      by_cases heq : M' = m'
      · subst heq
        simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, hstep1, finalizeStaircase_def]
        rw [popWhileMax_eq_self_of_lt hmax_acc']
        simp
      · have hm'ltM' : m' < M' := lt_of_le_of_ne hm'leM' (Ne.symm heq)
        have hstep2 :
            stackStep ⟨(M, m) :: acc, none, M', .up⟩ m' =
              ⟨(M, m) :: acc, some M', m', .down⟩ := by
          have hne : m' ≠ M' := ne_of_lt hm'ltM'
          have hnlt : ¬ (M' < m') := not_lt_of_gt hm'ltM'
          rw [stackStep_def]
          simp only [hne, hnlt, ↓reduceIte, popWhileMax_eq_self_of_lt hmax_acc']
        simp only [heq, ↓reduceIte, List.foldl_cons, List.foldl_nil, hstep1, hstep2,
          finalizeStaircase_def]
        rw [popWhileMin_eq_self_of_lt hmin_acc']
        simp
    | cons q2 tail2 =>
      have hvalid_tail : IsValidStaircaseStack ((M', m') :: q2 :: tail2) :=
        isValidStaircaseStack_tail hvalid
      have hm'ltM' : m' < M' := IsValidStaircaseStack.head_pair_lt_of_cons hvalid_tail
      have hstep2 :
          stackStep ⟨(M, m) :: acc, none, M', .up⟩ m' =
            ⟨(M, m) :: acc, some M', m', .down⟩ := by
        have hne : m' ≠ M' := ne_of_lt hm'ltM'
        have hnlt : ¬ (M' < m') := not_lt_of_gt hm'ltM'
        rw [stackStep_def]
        simp only [hne, hnlt, ↓reduceIte, popWhileMax_eq_self_of_lt hmax_acc']
      rw [canonStaircaseList_cons_cons, List.foldl_cons, List.foldl_cons, hstep1, hstep2,
        ih M' m' ((M, m) :: acc) hm'ltM' hmax_acc' hmin_acc' hvalid_tail]
      simp

/-- Every valid staircase stack `s` is realized by `canonStaircaseSeq L s`. -/
theorem staircaseStack_canonStaircaseSeq {L : ℕ} {s : List (GridPoint L × GridPoint L)}
    (hs : IsValidStaircaseStack s) :
    staircaseStack (canonStaircaseSeq L s) = s := by
  cases s with
  | nil => exact False.elim (hs.1 rfl)
  | cons p t =>
    rcases p with ⟨M, m⟩
    cases t with
    | nil =>
      have hmleM : m ≤ M := hs.2.2.2 (M, m) (by simp)
      rw [canonStaircaseSeq_def]
      dsimp only
      by_cases heq : M = m
      · subst heq
        simp only [↓reduceIte, staircaseStack_def, runStack_def, GridSeq.head_def, GridSeq.tail_def,
          List.head_cons, List.tail_cons, List.foldl_nil, finalizeStaircase_def, popWhileMax_nil,
          List.reverse_singleton]
      · have hmM : m < M := lt_of_le_of_ne hmleM (Ne.symm heq)
        have hne : m ≠ M := ne_of_lt hmM
        have hnlt : ¬ (M < m) := not_lt_of_gt hmM
        simp only [heq, ↓reduceIte, staircaseStack_def, runStack_def, GridSeq.head_def,
          GridSeq.tail_def, List.head_cons, List.tail_cons, List.foldl_cons, List.foldl_nil,
          stackStep_def, hne, hnlt, finalizeStaircase_def, popWhileMin_nil, List.reverse_singleton]
    | cons q rest =>
      have hmM : m < M := IsValidStaircaseStack.head_pair_lt_of_cons hs
      have hstep0 : stackStep ⟨[], none, M, .flat⟩ m = ⟨[], some M, m, .down⟩ := by
        have hne : m ≠ M := ne_of_lt hmM
        have hnlt : ¬ (M < m) := not_lt_of_gt hmM
        rw [stackStep_def]
        simp only [hne, hnlt, ↓reduceIte]
      rw [canonStaircaseSeq_def, staircaseStack_def, runStack_def, GridSeq.head_def,
        GridSeq.tail_def]
      dsimp only [List.head_cons, List.tail_cons]
      rw [List.foldl_cons, hstep0, finalizeStaircase_canonTail M m (q :: rest) [] hmM
        (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) hs]
      simp

end StaircaseCanonicalRealization

/-! ### Computability, Reparameterization, and Staircase Functional Classes -/

section StaircaseComputability

private lemma primrec_finalizeStaircase (L : ℕ) : Primrec (finalizeStaircase (L := L)) := by
  have htop := primrec_stackState_topPairs L
  have hpm := primrec_stackState_pendingMax L
  have hep := primrec_stackState_ePrev L
  have hnone : Primrec (fun st : StackState L ↦
      (st.ePrev, st.ePrev) :: popWhileMax st.ePrev st.topPairs) :=
    Primrec.list_cons.comp (hep.pair hep) ((primrec_popWhileMax L).comp hep htop)
  have hres : Primrec (fun stM : StackState L × GridPoint L ↦
      popWhileMin stM.2 stM.1.ePrev stM.1.topPairs) :=
    (primrec_popWhileMin L).comp
      ((Primrec.snd.pair (hep.comp Primrec.fst)).pair (htop.comp Primrec.fst))
  have hsome : Primrec₂ (fun (st : StackState L) (M : GridPoint L) ↦
      let res := popWhileMin M st.ePrev st.topPairs
      (res.1, st.ePrev) :: res.2) :=
    Primrec₂.mk (Primrec.list_cons.comp
      ((Primrec.fst.comp hres).pair (hep.comp Primrec.fst)) (Primrec.snd.comp hres))
  exact (Primrec.option_casesOn hpm hnone hsome).of_eq fun st ↦ by
    rw [finalizeStaircase_def]; cases st.pendingMax <;> rfl

/-- The complete staircase stack function `staircaseStack` is primitive recursive. -/
theorem primrec_staircaseStack (L : ℕ) : Primrec (staircaseStack (L := L)) :=
  (Primrec.list_reverse.comp ((primrec_finalizeStaircase L).comp (primrec_runStack L))).of_eq
    fun u ↦ (staircaseStack_def u).symm

/-- The complete staircase stack function `staircaseStack` is computable. -/
theorem computable_staircaseStack (L : ℕ) : Computable (staircaseStack (L := L)) :=
  (primrec_staircaseStack L).to_comp

private lemma primrec_canonStaircaseList (L : ℕ) : Primrec (canonStaircaseList (L := L)) := by
  have hstep : Primrec₂ (fun (_ : List (GridPoint L × GridPoint L))
      (q : (GridPoint L × GridPoint L) ×
        List (GridPoint L × GridPoint L) × List (GridPoint L)) ↦
      if q.2.1 = [] then (if q.1.1 = q.1.2 then [q.1.1] else [q.1.1, q.1.2])
      else q.1.1 :: q.1.2 :: q.2.2) := by
    refine Primrec₂.mk ?_
    have hq : Primrec (fun p : List (GridPoint L × GridPoint L) ×
        ((GridPoint L × GridPoint L) ×
          List (GridPoint L × GridPoint L) × List (GridPoint L)) ↦ p.2) := Primrec.snd
    have hq11 := Primrec.fst.comp (Primrec.fst.comp hq)
    have hq12 := Primrec.snd.comp (Primrec.fst.comp hq)
    have hq21 := Primrec.fst.comp (Primrec.snd.comp hq)
    have hq22 := Primrec.snd.comp (Primrec.snd.comp hq)
    have hsing := Primrec.ite (Primrec.eq.comp hq11 hq12)
      (Primrec.list_cons.comp hq11 (Primrec.const []))
      (Primrec.list_cons.comp hq11 (Primrec.list_cons.comp hq12 (Primrec.const [])))
    have htwo := Primrec.list_cons.comp hq11 (Primrec.list_cons.comp hq12 hq22)
    exact Primrec.ite (Primrec.eq.comp hq21 (Primrec.const [])) hsing htwo
  refine (Primrec.list_rec Primrec.id
    (Primrec.const ([] : List (GridPoint L))) hstep).of_eq fun s ↦ ?_
  induction s with
  | nil => rfl
  | cons p t ih =>
    dsimp only [id] at ih ⊢
    cases t with
    | nil => rfl
    | cons q rest =>
      rw [canonStaircaseList_cons_cons, ih]
      rfl

/-- The canonical staircase sequence realization `canonStaircaseSeq L` is primitive recursive. -/
theorem primrec_canonStaircaseSeq (L : ℕ) : Primrec (canonStaircaseSeq L) := by
  have hmk : Primrec (fun y : GridPoint L × List (GridPoint L) ↦
      (gridSeqEquivProd L).symm y) :=
    (Primrec.encode_iff (f := (gridSeqEquivProd L).symm)).mp
      (Primrec.encode : Primrec (Encodable.encode : GridPoint L × List (GridPoint L) → ℕ))
  have hcons : Primrec₂ (fun (_ : List (GridPoint L × GridPoint L))
      (q : (GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L)) ↦
      if q.2 = [] then (if q.1.1 = q.1.2 then (q.1.1, []) else (q.1.1, [q.1.2]))
      else (q.1.1, q.1.2 :: canonStaircaseList q.2)) := by
    refine Primrec₂.mk ?_
    have hq : Primrec (fun p : List (GridPoint L × GridPoint L) ×
        ((GridPoint L × GridPoint L) × List (GridPoint L × GridPoint L)) ↦ p.2) := Primrec.snd
    have hq11 := Primrec.fst.comp (Primrec.fst.comp hq)
    have hq12 := Primrec.snd.comp (Primrec.fst.comp hq)
    have hq2 := Primrec.snd.comp hq
    have hsing := Primrec.ite (Primrec.eq.comp hq11 hq12)
      (hq11.pair (Primrec.const []))
      (hq11.pair (Primrec.list_cons.comp hq12 (Primrec.const [])))
    have htwo := hq11.pair (Primrec.list_cons.comp hq12 ((primrec_canonStaircaseList L).comp hq2))
    exact Primrec.ite (Primrec.eq.comp hq2 (Primrec.const [])) hsing htwo
  have hprod := Primrec.list_casesOn
    (Primrec.id : Primrec (id : List (GridPoint L × GridPoint L) → _))
    (Primrec.const ((⊥ : GridPoint L), ([] : List (GridPoint L)))) hcons
  exact (hmk.comp hprod).of_eq fun s ↦ by
    rw [canonStaircaseSeq_def]
    cases s with
    | nil => rfl
    | cons p t =>
      cases t with
      | nil => dsimp only [id]; simp only [↓reduceIte]; split_ifs <;> rfl
      | cons q rest => dsimp only [id]; simp [List.cons_ne_nil]; rfl

/-- The canonical staircase sequence realization `canonStaircaseSeq L` is computable. -/
theorem computable_canonStaircaseSeq (L : ℕ) : Computable (canonStaircaseSeq L) :=
  (primrec_canonStaircaseSeq L).to_comp

/-- Discrete-time reparameterization invariance for `staircaseStackFin`: for every monotone
surjection `φ : Fin (m + 1) → Fin (n + 1)`, `staircaseStackFin (u ∘ φ) = staircaseStackFin u`. -/
theorem staircaseStackFin_comp_monotone_surjective {L m n : ℕ} (u : Fin (n + 1) → GridPoint L)
    {φ : Fin (m + 1) → Fin (n + 1)} (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    staircaseStackFin (u ∘ φ) = staircaseStackFin u := by
  rw [staircaseStackFin_def, staircaseStackFin_def, staircaseStack_def, staircaseStack_def,
    runStack_comp_monotone_surjective u hmono hsurj]

/-- Staircase rate-independence: $F$ depends on $u \in \mathcal{G}_L^+$ only through its complete
Mayergoyz staircase stack $\Pi_n^{\mathrm{st}}(u)$. -/
@[expose]
def IsRateIndependentStaircase {L : ℕ} {β : Type*} (F : GridSeq L → β) : Prop :=
  ∀ u v : GridSeq L, staircaseStack u = staircaseStack v → F u = F v

/-- Definitional characterization of `IsRateIndependentStaircase`. -/
lemma isRateIndependentStaircase_def {L : ℕ} {β : Type*} (F : GridSeq L → β) :
    IsRateIndependentStaircase F =
      (∀ u v : GridSeq L, staircaseStack u = staircaseStack v → F u = F v) := rfl

/-- Unfolding equivalence for `IsRateIndependentStaircase`. -/
@[simp, grind =]
lemma isRateIndependentStaircase_iff {L : ℕ} {β : Type*} {F : GridSeq L → β} :
    IsRateIndependentStaircase F ↔
      ∀ u v : GridSeq L, staircaseStack u = staircaseStack v → F u = F v := Iff.rfl

/-- Class $\mathcal{R}^{\mathrm{st}}$ of all computable real-valued functionals factoring through
`staircaseStack`. -/
@[expose]
def IsInClassRStaircase (L : ℕ) (F : GridSeq L → ℝ) : Prop :=
  IsRateIndependentStaircase F ∧ IsComputableRealFunctional F

/-- Definitional characterization of `IsInClassRStaircase`. -/
lemma isInClassRStaircase_def (L : ℕ) (F : GridSeq L → ℝ) :
    IsInClassRStaircase L F = (IsRateIndependentStaircase F ∧ IsComputableRealFunctional F) := rfl

/-- Unfolding equivalence for `IsInClassRStaircase`. -/
@[simp, grind =]
lemma isInClassRStaircase_iff (L : ℕ) {F : GridSeq L → ℝ} :
    IsInClassRStaircase L F ↔ IsRateIndependentStaircase F ∧ IsComputableRealFunctional F :=
  Iff.rfl

/-- Rational class $\mathcal{R}_{\mathbb{Q}}^{\mathrm{st}}$ of computable rational functionals
factoring through `staircaseStack`. -/
@[expose]
def IsInClassRRatStaircase (L : ℕ) (F : GridSeq L → ℚ) : Prop :=
  IsRateIndependentStaircase F ∧ Computable F

/-- Definitional characterization of `IsInClassRRatStaircase`. -/
lemma isInClassRRatStaircase_def (L : ℕ) (F : GridSeq L → ℚ) :
    IsInClassRRatStaircase L F = (IsRateIndependentStaircase F ∧ Computable F) := rfl

/-- Unfolding equivalence for `IsInClassRRatStaircase`. -/
@[simp, grind =]
lemma isInClassRRatStaircase_iff (L : ℕ) {F : GridSeq L → ℚ} :
    IsInClassRRatStaircase L F ↔ IsRateIndependentStaircase F ∧ Computable F := Iff.rfl

/-- Every functional in $\mathcal{R}_{\mathbb{Q}}^{\mathrm{st}}$ induces a functional in
$\mathcal{R}^{\mathrm{st}}$. -/
lemma IsInClassRRatStaircase.toReal {L : ℕ} {F : GridSeq L → ℚ} (hF : IsInClassRRatStaircase L F) :
    IsInClassRStaircase L (fun u ↦ (F u : ℝ)) := by
  refine ⟨fun u v huv ↦ congrArg Rat.cast (hF.1 u v huv),
    fun u _ ↦ F u, (hF.2.comp Computable.fst).to₂, fun u k ↦ ?_⟩
  simp only [sub_self, abs_zero]
  exact zpow_nonneg (by norm_num) _

end StaircaseComputability

end Papers.arxiv_2605_18885

end
