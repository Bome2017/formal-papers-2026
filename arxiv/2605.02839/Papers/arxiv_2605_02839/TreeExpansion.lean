module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.MarkedBinaryTrees
public import Papers.arxiv_2605_02839.MarkedTreeWeights
public import Papers.arxiv_2605_02839.Normalization
import all Papers.arxiv_2605_02839.Normalization

/-!
# Marked Binary Tree Expansion of Birkhoff Normal Forms

This module formalizes Theorem 3 (`\label{theo:NF_ndof}`, eq. `\label{Lam=muQ}`), Lemma 8.1
(`\label{lem:muQ}`, eq. `\label{Lambda=sum}`), the explicit low-order formulas for
$\Lambda_1, \Lambda_2, \Lambda_3$, and the unconditional normal form expansion eq. (2.7) from D.
Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2):

- `opLambdaTrue_eq_sum_mu_opQ`: for every $s \ge 1$,
  $\Lambda_s = \sum_{t \in \mathcal{T}_s^\circ} \mu_t Q[t]$.
- Explicit low-order expansions `opLambdaTrue_two` and `opLambdaTrue_three` (alongside
  `opLambdaTrue_one` in `Normalization.lean`) matching `hamcomb05.tex:420-434`.
- `eq_Nm_sumsum`, `eq_Nm_sumsum_homEval`, `eq_Nm_sumsum_opLambda`, and
  `homPart_NNormSeries_eq_sumsum`: the unconditional normal form expansion eq. (2.7) for all
  $m \ge 3$.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators

public section

variable {n : ℕ}

/-! ## 1. Tree Tuples, Right-Product Normalizations, and `nestOpBLast` Expansions -/

private def treesOfLengths : List ℕ → Finset (List MFBT)
  | [] => {[]}
  | c :: cs => (markedTreesOfLeaves c).biUnion fun t => (treesOfLengths cs).image (t :: ·)

private theorem mem_treesOfLengths_iff (cs : List ℕ) (ts : List MFBT) :
    ts ∈ treesOfLengths cs ↔ ts.map BinaryTree.numLeaves = cs := by
  induction cs generalizing ts with
  | nil => simp [treesOfLengths]
  | cons c cs ih =>
    simp only [treesOfLengths, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, ts', hts', rfl⟩
      rw [mem_markedTreesOfLeaves_iff] at ht
      rw [ih] at hts'
      simp [ht, hts']
    · intro h
      cases ts with
      | nil => simp at h
      | cons t ts' =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨t, (mem_markedTreesOfLeaves_iff c t).mpr h.1, ts', (ih ts').mpr h.2, rfl⟩

private theorem sum_treesOfLengths_cons {M : Type*} [AddCommMonoid M]
    (c : ℕ) (cs : List ℕ) (f : List MFBT → M) :
    ∑ ts ∈ treesOfLengths (c :: cs), f ts =
      ∑ t ∈ markedTreesOfLeaves c, ∑ ts ∈ treesOfLengths cs, f (t :: ts) := by
  rw [treesOfLengths, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ => Finset.sum_image ?_
    intro ts₁ _ ts₂ _ h
    exact (List.cons.inj h).2
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun ts h₁ h₂ => ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, hEq⟩
    exact hne (List.cons.inj hEq).1.symm

private def treeLists : ℕ → ℕ → Finset (List MFBT)
  | 0, total => if total = 0 then {[]} else ∅
  | r + 1, total =>
    (Finset.Icc 1 total).biUnion fun c =>
      (markedTreesOfLeaves c).biUnion fun t => (treeLists r (total - c)).image (t :: ·)

private theorem mem_treeLists_iff (r total : ℕ) (ts : List MFBT) :
    ts ∈ treeLists r total ↔ ts.length = r ∧ (ts.map BinaryTree.numLeaves).sum = total := by
  induction r generalizing total ts with
  | zero =>
    simp only [treeLists]
    cases ts with
    | nil => split_ifs with h <;> simp [h, eq_comm]
    | cons _ _ => split_ifs <;> simp
  | succ r ih =>
    simp only [treeLists, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨c, _, t, ht, ts', hts', rfl⟩
      rw [mem_markedTreesOfLeaves_iff] at ht
      rcases (ih (total - c) ts').mp hts' with ⟨hlen, hsum⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons, hlen, ht, hsum, true_and]
      omega
    · rintro ⟨hlen, hsum⟩
      cases ts with
      | nil => simp at hlen
      | cons t ts' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.map_cons, List.sum_cons] at hsum
        refine ⟨t.numLeaves, ⟨t.numLeaves_pos, by omega⟩, t,
          (mem_markedTreesOfLeaves_iff t.numLeaves t).mpr rfl, ts',
          (ih (total - t.numLeaves) ts').mpr ⟨hlen, by omega⟩, rfl⟩

private theorem sum_treeLists_succ {M : Type*} [AddCommMonoid M]
    (r total : ℕ) (f : List MFBT → M) :
    ∑ ts ∈ treeLists (r + 1) total, f ts =
      ∑ c ∈ Finset.Icc 1 total, ∑ t ∈ markedTreesOfLeaves c,
        ∑ ts ∈ treeLists r (total - c), f (t :: ts) := by
  rw [treeLists, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_image ?_
      intro ts₁ _ ts₂ _ h
      exact (List.cons.inj h).2
    · intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun ts h₁ h₂ => ?_
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, hEq⟩
      exact hne (List.cons.inj hEq).1.symm
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun ts h₁ h₂ => ?_
    rcases Finset.mem_biUnion.mp h₁ with ⟨t₁, ht₁, h₁'⟩
    rcases Finset.mem_image.mp h₁' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp h₂ with ⟨t₂, ht₂, h₂'⟩
    rcases Finset.mem_image.mp h₂' with ⟨_, _, hEq⟩
    have ht : t₁ = t₂ := (List.cons.inj hEq).1.symm
    subst ht
    rw [mem_markedTreesOfLeaves_iff] at ht₁ ht₂
    exact hne (ht₁.symm.trans ht₂)

private theorem list_sum_ge_mul_length_local {minVal : ℕ} {l : List ℕ}
    (hmin : ∀ a ∈ l, minVal ≤ a) : l.length * minVal ≤ l.sum := by
  induction l with | nil => simp | cons a r ih =>
    have := hmin a (by simp); have := ih fun x hx => hmin x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]; nlinarith

private theorem mem_list_add_mul_le_sum_local {minVal : ℕ} {l : List ℕ}
    (hmin : ∀ x ∈ l, minVal ≤ x) {a : ℕ} (ha : a ∈ l) : (l.length - 1) * minVal + a ≤ l.sum := by
  rcases List.append_of_mem ha with ⟨l₁, l₂, rfl⟩
  have h1 := list_sum_ge_mul_length_local (l := l₁) fun x hx => hmin x (by simp [hx])
  have h2 := list_sum_ge_mul_length_local (l := l₂) fun x hx => hmin x (by simp [hx])
  simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]
  rw [show l₁.length + (l₂.length + 1) - 1 = l₁.length + l₂.length by omega, Nat.add_mul]; omega

private theorem sum_biUnion_cons_local {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (T : α → Finset (List α)) (f : List α → M) :
    ∑ l ∈ S.biUnion (fun a => (T a).image (a :: ·)), f l =
      ∑ a ∈ S, ∑ rest ∈ T a, f (a :: rest) := by
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_image fun _ _ _ _ h => (List.cons.inj h).2
  · intro a _ b _ hab; refine Finset.disjoint_left.mpr fun l hla hlb => ?_
    rcases Finset.mem_image.mp hla with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hlb with ⟨_, _, h⟩; exact hab (List.cons.inj h).1.symm

private theorem comps_succ_eq (minVal r total : ℕ) :
    comps minVal (r + 1) total =
      (Finset.Icc minVal total).biUnion fun a => (comps minVal r (total - a)).image (a :: ·) := by
  ext l
  simp only [mem_comps_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  cases l with
  | nil => simp
  | cons a rest =>
    constructor
    · rintro ⟨hlen, hsum, hmin⟩
      exact ⟨a, ⟨hmin a (by simp), by simp only [List.sum_cons] at hsum; omega⟩, rest,
        ⟨by simpa using hlen, by simp only [List.sum_cons] at hsum; omega,
          fun x hx => hmin x (List.mem_cons_of_mem a hx)⟩, rfl⟩
    · rintro ⟨a', ⟨ha1, ha2⟩, rest', ⟨hlen, hsum, hmin⟩, hEq⟩
      rcases List.cons.inj hEq with ⟨rfl, rfl⟩
      exact ⟨by simp [hlen], by simp [hsum]; omega,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha1) (hmin x)⟩

private theorem nestOpBLast_singleton (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (c : ℕ) (G : ℕ → FormalSeries n) :
    nestOpBLast lam P Q [c] G = Q c G := rfl

private theorem nestOpBLast_cons_cons (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (c c' : ℕ) (cs : List ℕ)
    (G : ℕ → FormalSeries n) :
    nestOpBLast lam P Q (c :: c' :: cs) G =
      poissonBracket (opB lam (P c G))
        (nestOpBLast lam P Q (c' :: cs) (fun i => G (i + c))) := rfl

private theorem homEval_eq (P : (ℕ → FormalSeries n) → FormalSeries n)
    (H : FormalSeries n) (s k : ℕ) :
    homEval P H s k = ∑ js ∈ comps 3 s k, P (fun i => homPart (js.getD i 0) H) := rfl

private theorem sum_comps_treesOfLengths {M : Type*} [AddCommMonoid M]
    (r total : ℕ) (f : List MFBT → M) :
    ∑ cs ∈ comps 1 r total, ∑ ts ∈ treesOfLengths cs, f ts =
      ∑ ts ∈ treeLists r total, f ts := by
  induction r generalizing total f with
  | zero =>
    rw [comps_zero, treeLists]
    split_ifs <;> simp [treesOfLengths]
  | succ r ih =>
    rw [comps_succ_eq, sum_biUnion_cons_local, sum_treeLists_succ]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [sum_treesOfLengths_cons]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ih (total - c) fun ts => f (t :: ts)

private def rightProductUnmarkedLast : List MFBT → MFBT
  | [] => .nil
  | [t] => t
  | t :: t' :: ts => mulMFBT t (rightProductUnmarkedLast (t' :: ts))

private theorem rightProductUnmarkedLast_append_singleton (fs : List MFBT) (base : MFBT) :
    rightProductUnmarkedLast (fs ++ [base]) = rightProductM (fs.map (·, false)) base := by
  induction fs with
  | nil => simp [rightProductUnmarkedLast]
  | cons a fs ih =>
    rcases List.exists_cons_of_ne_nil (by simp : fs ++ [base] ≠ []) with ⟨b, bs, hEq⟩
    rw [List.cons_append, hEq, rightProductUnmarkedLast, ← hEq, ih]
    simp [mulMFBT_apply]

private theorem rightProductUnmarkedLast_eq_dropLast_getLast {ts : List MFBT} (hts : ts ≠ []) :
    rightProductUnmarkedLast ts =
      rightProductM (ts.dropLast.map (·, false)) (ts.getLast hts) := by
  conv_lhs => rw [← List.dropLast_append_getLast hts]
  exact rightProductUnmarkedLast_append_singleton ts.dropLast (ts.getLast hts)

private def rightProductLastCmul : List MFBT → MFBT
  | [] => .nil
  | [t] => t
  | [t₁, t₀] => cmulMFBT t₁ t₀
  | t :: t₁ :: t₀ :: ts => mulMFBT t (rightProductLastCmul (t₁ :: t₀ :: ts))

private theorem rightProductLastCmul_append_two (fs : List MFBT) (t₁ t₀ : MFBT) :
    rightProductLastCmul (fs ++ [t₁, t₀]) =
      rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀ := by
  induction fs with
  | nil => simp [rightProductLastCmul, cmulMFBT_apply]
  | cons a fs ih =>
    rcases List.exists_cons_of_ne_nil (by simp : fs ++ [t₁, t₀] ≠ []) with ⟨u, us, h1⟩
    have hus : us ≠ [] := by
      intro h; rw [h] at h1
      have := congrArg List.length h1
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    rcases List.exists_cons_of_ne_nil hus with ⟨v, vs, rfl⟩
    rw [List.cons_append, h1, rightProductLastCmul, ← h1, ih]
    simp [mulMFBT_apply]

private theorem exists_append_two_of_two_le_length {α : Type*} :
    ∀ (ts : List α), 2 ≤ ts.length → ∃ (fs : List α) (a b : α), ts = fs ++ [a, b]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨[], a, b, rfl⟩
  | x :: y :: z :: rest, _ => by
    rcases exists_append_two_of_two_le_length (y :: z :: rest) (by simp) with ⟨fs, a, b, hEq⟩
    exact ⟨x :: fs, a, b, by simp [hEq]⟩

private theorem nestOpBLast_marked_one_eq_sum (lam : Fin n → ℂ) {N : ℕ}
    (ih : ∀ c, 1 ≤ c → c < N → ∀ G',
      opLambdaTrue lam c G' = ∑ t ∈ markedTreesOfLeaves c, (muMFBT t : ℂ) • opQMarked lam t G')
    (cs : List ℕ) (hcs_ne : cs ≠ []) (hcs : ∀ c ∈ cs, 1 ≤ c ∧ c < N)
    (G : ℕ → FormalSeries n) :
    nestOpBLast lam (opLambdaTrue lam) (fun _ G' => G' 0) (cs ++ [1]) G =
      ∑ ts ∈ treesOfLengths cs,
        ((ts.map muMFBT).prod : ℂ) •
          opQMarked lam (rightProductM (ts.map (·, false)) .nil) G := by
  match cs with
  | [] => exact (hcs_ne rfl).elim
  | [c] =>
    have hc := hcs c (by simp)
    rw [List.singleton_append, nestOpBLast_cons_cons, nestOpBLast_singleton, ih c hc.1 hc.2 G,
      map_sum, poissonBracket_sum_left, sum_treesOfLengths_cons]
    simp only [treesOfLengths, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htl : t.numLeaves = c := (mem_markedTreesOfLeaves_iff c t).mp ht
    rw [map_smul, poissonBracket_smul_left, List.map_singleton, List.prod_singleton,
      List.map_singleton, rightProductM_cons, rightProductM_nil,
      show G (0 + c) = opQMarked lam .nil (fun i => G (i + t.numLeaves)) by simp [htl],
      opQMarked_mul, mulMFBT_apply]
  | c :: c' :: rest =>
    have hc := hcs c (by simp)
    have hrec := nestOpBLast_marked_one_eq_sum lam ih (c' :: rest) (List.cons_ne_nil c' rest)
      (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (fun i => G (i + c))
    change poissonBracket (opB lam (opLambdaTrue lam c G))
        (nestOpBLast lam (opLambdaTrue lam) (fun _ G' => G' 0)
          ((c' :: rest) ++ [1]) (fun i => G (i + c))) = _
    rw [ih c hc.1 hc.2 G, hrec, map_sum, poissonBracket_sum_left,
      sum_treesOfLengths_cons c (c' :: rest)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htl : t.numLeaves = c := (mem_markedTreesOfLeaves_iff c t).mp ht
    rw [map_smul, poissonBracket_smul_left, poissonBracket_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ts _ => ?_
    rw [poissonBracket_smul_right, smul_smul, ← Rat.cast_mul,
      show muMFBT t * (ts.map muMFBT).prod = ((t :: ts).map muMFBT).prod by simp,
      ← htl, opQMarked_mul, mulMFBT_apply]
    simp only [List.map_cons, rightProductM_cons]

private theorem nestOpBLast_marked_eq_sum (lam : Fin n → ℂ) {N : ℕ}
    (ih : ∀ c, 1 ≤ c → c < N → ∀ G',
      opLambdaTrue lam c G' = ∑ t ∈ markedTreesOfLeaves c, (muMFBT t : ℂ) • opQMarked lam t G')
    (cs : List ℕ) (hcs_ne : cs ≠ []) (hcs : ∀ c ∈ cs, 1 ≤ c ∧ c < N)
    (G : ℕ → FormalSeries n) :
    nestOpBLast lam (opLambdaTrue lam) (opLambdaTrue lam) cs G =
      ∑ ts ∈ treesOfLengths cs,
        ((ts.map muMFBT).prod : ℂ) • opQMarked lam (rightProductUnmarkedLast ts) G := by
  match cs with
  | [] => exact (hcs_ne rfl).elim
  | [c] =>
    have hc := hcs c (by simp)
    rw [nestOpBLast_singleton, ih c hc.1 hc.2 G, sum_treesOfLengths_cons, treesOfLengths]
    simp [rightProductUnmarkedLast]
  | c :: c' :: rest =>
    have hc := hcs c (by simp)
    have hrec := nestOpBLast_marked_eq_sum lam ih (c' :: rest) (List.cons_ne_nil c' rest)
      (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (fun i => G (i + c))
    rw [nestOpBLast_cons_cons, ih c hc.1 hc.2 G, hrec, map_sum, poissonBracket_sum_left,
      sum_treesOfLengths_cons c (c' :: rest)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htl : t.numLeaves = c := (mem_markedTreesOfLeaves_iff c t).mp ht
    rw [map_smul, poissonBracket_smul_left, poissonBracket_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ts hts => ?_
    have hmap := (mem_treesOfLengths_iff (c' :: rest) ts).mp hts
    rcases List.exists_cons_of_ne_nil (l := ts) (fun h => by simp [h] at hmap) with
      ⟨t', ts', rfl⟩
    rw [poissonBracket_smul_right, smul_smul, ← Rat.cast_mul,
      show muMFBT t * ((t' :: ts').map muMFBT).prod = ((t :: t' :: ts').map muMFBT).prod by simp,
      ← htl, opQMarked_mul]
    rfl

private theorem nestOpBLast_marked_opA_eq_sum (lam : Fin n → ℂ) {N : ℕ}
    (ih : ∀ c, 1 ≤ c → c < N → ∀ G',
      opLambdaTrue lam c G' = ∑ t ∈ markedTreesOfLeaves c, (muMFBT t : ℂ) • opQMarked lam t G')
    (cs : List ℕ) (hcs_len : 2 ≤ cs.length) (hcs : ∀ c ∈ cs, 1 ≤ c ∧ c < N)
    (G : ℕ → FormalSeries n) :
    nestOpBLast lam (opLambdaTrue lam) (fun k G' => opA lam (opLambdaTrue lam k G')) cs G =
      ∑ ts ∈ treesOfLengths cs,
        ((ts.map muMFBT).prod : ℂ) • opQMarked lam (rightProductLastCmul ts) G := by
  match cs with
  | [] => simp at hcs_len
  | [_] => simp at hcs_len
  | [c₁, c₂] =>
    have hc₁ := hcs c₁ (by simp)
    have hc₂ := hcs c₂ (by simp)
    rw [nestOpBLast_cons_cons, nestOpBLast_singleton, ih c₁ hc₁.1 hc₁.2 G,
      ih c₂ hc₂.1 hc₂.2 (fun i => G (i + c₁)), map_sum, poissonBracket_sum_left,
      sum_treesOfLengths_cons]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    have ht₁l : t₁.numLeaves = c₁ := (mem_markedTreesOfLeaves_iff c₁ t₁).mp ht₁
    rw [map_smul, poissonBracket_smul_left, map_sum, poissonBracket_sum_right, Finset.smul_sum,
      sum_treesOfLengths_cons c₂ []]
    simp only [treesOfLengths, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun t₀ _ => ?_
    rw [map_smul, poissonBracket_smul_right, smul_smul, ← Rat.cast_mul,
      show muMFBT t₁ * muMFBT t₀ = ([t₁, t₀].map muMFBT).prod by simp,
      ← ht₁l, opQMarked_cmul]
    rfl
  | c :: c' :: c'' :: rest =>
    have hc := hcs c (by simp)
    have hrec := nestOpBLast_marked_opA_eq_sum lam ih (c' :: c'' :: rest) (by simp)
      (fun x hx => hcs x (List.mem_cons_of_mem c hx)) (fun i => G (i + c))
    change poissonBracket (opB lam (opLambdaTrue lam c G))
        (nestOpBLast lam (opLambdaTrue lam) (fun k G' => opA lam (opLambdaTrue lam k G'))
          (c' :: c'' :: rest) (fun i => G (i + c))) = _
    rw [ih c hc.1 hc.2 G, hrec, map_sum, poissonBracket_sum_left,
      sum_treesOfLengths_cons c (c' :: c'' :: rest)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htl : t.numLeaves = c := (mem_markedTreesOfLeaves_iff c t).mp ht
    rw [map_smul, poissonBracket_smul_left, poissonBracket_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ts hts => ?_
    have hmap := (mem_treesOfLengths_iff (c' :: c'' :: rest) ts).mp hts
    have hlen : 2 ≤ ts.length := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_cons] at this
      omega
    rcases exists_append_two_of_two_le_length ts hlen with ⟨fs, t₁, t₀, rfl⟩
    rw [poissonBracket_smul_right, smul_smul, ← Rat.cast_mul,
      show muMFBT t * ((fs ++ [t₁, t₀]).map muMFBT).prod =
        ((t :: (fs ++ [t₁, t₀])).map muMFBT).prod by simp,
      ← htl, opQMarked_mul, rightProductLastCmul_append_two,
      show t :: (fs ++ [t₁, t₀]) = (t :: fs) ++ [t₁, t₀] by rfl,
      rightProductLastCmul_append_two, mulMFBT_apply]
    simp only [List.map_cons, List.cons_append, rightProductM_cons]

/-! ## 2. Fiberwise Regrouping and Combinatorial Identities for $\mu_t$ -/

private theorem sum_smul_opQMarked_fiberwise {α : Type*} (lam : Fin n → ℂ)
    (G : ℕ → FormalSeries n) (S : Finset α) (T : Finset MFBT) (π : α → MFBT)
    (hπ : ∀ x ∈ S, π x ∈ T) (w : α → ℚ) :
    ∑ x ∈ S, (w x : ℂ) • opQMarked lam (π x) G =
      ∑ u ∈ T, ((∑ x ∈ S with π x = u, w x : ℚ) : ℂ) • opQMarked lam u G := by
  rw [← Finset.sum_fiberwise_of_maps_to hπ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Rat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

private theorem numLeaves_rightProductM (fs : List (MFBT × Bool)) (base : MFBT) :
    (rightProductM fs base).numLeaves =
      (fs.map fun p => p.1.numLeaves).sum + base.numLeaves := by
  induction fs with
  | nil => simp
  | cons _ _ ih =>
    simp only [rightProductM_cons, BinaryTree.numLeaves, List.map_cons, List.sum_cons, ih]; omega

private theorem numLeaves_rightProductM_unmarked (fs : List MFBT) (base : MFBT) :
    (rightProductM (fs.map (·, false)) base).numLeaves =
      (fs.map BinaryTree.numLeaves).sum + base.numLeaves := by
  rw [numLeaves_rightProductM, List.map_map]; rfl

private theorem numLeaves_rightProductM_cmul (fs : List MFBT) (t₁ t₀ : MFBT) :
    (rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀).numLeaves =
      (fs.map BinaryTree.numLeaves).sum + t₁.numLeaves + t₀.numLeaves := by
  rw [numLeaves_rightProductM, List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton]
  have hmap : (fs.map ((fun p : MFBT × Bool => p.1.numLeaves) ∘ (·, false))) =
      fs.map BinaryTree.numLeaves := List.map_congr_left fun _ _ => rfl
  rw [hmap]

private theorem length_le_sum_numLeaves (fs : List MFBT) :
    fs.length ≤ (fs.map BinaryTree.numLeaves).sum := by
  induction fs with
  | nil => simp
  | cons a l ih =>
    have := a.numLeaves_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem map_fst_map_false (fs : List MFBT) : (fs.map (·, false)).map Prod.fst = fs := by
  induction fs with | nil => rfl | cons _ _ ih => simp [ih]

private theorem eq_map_false_of_forall_snd_false {l : List (MFBT × Bool)}
    (hfalse : ∀ p ∈ l, p.2 = false) : l = (l.map Prod.fst).map (·, false) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp : p.2 = false := hfalse p (by simp)
    have hl := ih fun q hq => hfalse q (List.mem_cons_of_mem p hq)
    cases p with
    | mk a _ =>
      dsimp only at hp; subst hp
      exact congrArg ((a, false) :: ·) hl

private theorem map_false_injective :
    Function.Injective (fun fs : List MFBT => fs.map (·, false)) := by
  intro a b h
  have h' := congrArg (List.map Prod.fst) h
  dsimp only at h'
  rwa [map_fst_map_false, map_fst_map_false] at h'

private theorem exists_cmul_split_of_not_forall_false (t : MFBT)
    (h : ¬ ∀ p ∈ basicRightFactorsM t, p.2 = false) :
    ∃ (fs : List MFBT) (t₁ t₀ : MFBT),
      t = rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀ := by
  induction t with
  | nil => exfalso; exact h fun p hp => by simp at hp
  | node b a r _ ihr =>
    cases b with
    | true => exact ⟨[], a, r, by simp⟩
    | false =>
      have hr : ¬ ∀ p ∈ basicRightFactorsM r, p.2 = false := by
        intro hall; apply h; intro p hp
        simp only [basicRightFactorsM_node, List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact hall p hp
      rcases ihr hr with ⟨fs, t₁, t₀, hEq⟩
      exact ⟨a :: fs, t₁, t₀, by
        simp only [List.map_cons, List.cons_append, rightProductM_cons, ← hEq]⟩

private theorem split_cmul_list_unique :
    ∀ (l₁ l₂ : List (MFBT × Bool)) (a₁ a₂ : MFBT) (r₁ r₂ : List (MFBT × Bool)),
      (∀ p ∈ l₁, p.2 = false) → (∀ p ∈ l₂, p.2 = false) →
      l₁ ++ (a₁, true) :: r₁ = l₂ ++ (a₂, true) :: r₂ →
      l₁ = l₂ ∧ a₁ = a₂ ∧ r₁ = r₂
  | [], [], a₁, a₂, r₁, r₂, _, _, h => by
    simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], p :: l₂, a₁, a₂, r₁, r₂, _, hl₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hp : p.2 = false := hl₂ p (by simp)
    have ht := congrArg Prod.snd h.1
    simp [hp] at ht
  | p :: l₁, [], a₁, a₂, r₁, r₂, hl₁, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    have hp : p.2 = false := hl₁ p (by simp)
    have ht := congrArg Prod.snd h.1
    simp [hp] at ht
  | p₁ :: l₁, p₂ :: l₂, a₁, a₂, r₁, r₂, hl₁, hl₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases split_cmul_list_unique l₁ l₂ a₁ a₂ r₁ r₂
      (fun q hq => hl₁ q (List.mem_cons_of_mem p₁ hq))
      (fun q hq => hl₂ q (List.mem_cons_of_mem p₁ hq)) htail with ⟨h1, h2, h3⟩
    exact ⟨congrArg (p₁ :: ·) h1, h2, h3⟩

private theorem coeff_balance_unmarked {s : ℕ} {u : MFBT}
    (hu : u ∈ markedTreesOfLeaves (s + 2))
    (hfalse : ∀ p ∈ basicRightFactorsM u, p.2 = false) :
    let Spos := (Finset.Icc 1 (s + 1)).sigma fun r => treeLists r (s + 1)
    let Sneg := (Finset.Icc 2 (s + 2)).sigma fun r => treeLists r (s + 2)
    (∑ x ∈ Spos with rightProductM (x.2.map (·, false)) .nil = u,
        (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) -
      (∑ x ∈ Sneg with rightProductUnmarkedLast x.2 = u,
        (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) +
      (∑ x ∈ Sneg with rightProductLastCmul x.2 = u,
        (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) = muMFBT u := by
  intro Spos Sneg
  have hu_len : u.numLeaves = s + 2 := (mem_markedTreesOfLeaves_iff (s + 2) u).mp hu
  have hk_ge : 2 ≤ rightBackslashLenM u := by
    cases u with
    | nil => simp at hu_len
    | node _ _ r => simpa [rightBackslashLenM_node] using rightBackslashLenM_pos r
  have hk_le : rightBackslashLenM u ≤ s + 2 := by
    rw [← hu_len]; exact rightBackslashLenM_le_numLeaves u
  set k := rightBackslashLenM u
  set fs := (basicRightFactorsM u).map Prod.fst
  have hbf_eq : basicRightFactorsM u = fs.map (·, false) :=
    eq_map_false_of_forall_snd_false hfalse
  have hbf_len : (basicRightFactorsM u).length = k - 1 := by
    have := lem_right_length u; omega
  have hlen_fs : fs.length = k - 1 := by simpa [fs] using hbf_len
  have hu_eq : rightProductM (fs.map (·, false)) .nil = u := by
    rw [← hbf_eq, rightProductM_basicRightFactorsM]
  have hsum_fs : (fs.map BinaryTree.numLeaves).sum = s + 1 := by
    have := numLeaves_rightProductM_unmarked fs .nil
    rw [hu_eq, hu_len, BinaryTree.numLeaves] at this
    omega
  have hpos_sum :
      (∑ x ∈ Spos with rightProductM (x.2.map (·, false)) .nil = u,
          (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) =
        ((basicRightFactorsM u).map fun p => muMFBT p.1).prod / ((k - 1).factorial : ℚ) := by
    have hfilter : Spos.filter (fun x => rightProductM (x.2.map (·, false)) .nil = u) =
        {⟨k - 1, fs⟩} := by
      ext ⟨r, ts⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff,
        Finset.mem_singleton, Sigma.mk.injEq, Spos]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hts_len, _⟩, hpi⟩
        have hts_eq : ts = fs := map_false_injective (by
          dsimp only; rw [← hbf_eq]; exact (lem_right_unique u _).mp hpi)
        subst hts_eq
        exact ⟨by rw [← hts_len, hlen_fs], heq_of_eq rfl⟩
      · rintro ⟨rfl, hts⟩
        cases hts
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hlen_fs, hsum_fs⟩⟩, hu_eq⟩
    have hmu_fs : fs.map muMFBT = (basicRightFactorsM u).map fun p => muMFBT p.1 := by
      rw [List.map_map]
      rfl
    rw [hfilter, Finset.sum_singleton]
    change (fs.map muMFBT).prod / ((k - 1).factorial : ℚ) = _
    rw [hmu_fs]
  have hid_sum :
      (∑ x ∈ Sneg with rightProductUnmarkedLast x.2 = u,
          (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) =
        ∑ m ∈ Finset.Icc 1 (k - 1),
          (((basicRightFactorsM u).take (k - m)).map fun p => muMFBT p.1).prod *
            muMFBT (rightProductM ((basicRightFactorsM u).drop (k - m)) .nil) /
              ((k + 1 - m).factorial : ℚ) := by
    let f : ℕ → Σ _ : ℕ, List MFBT := fun m =>
      ⟨k + 1 - m, fs.take (k - m) ++ [rightProductM ((basicRightFactorsM u).drop (k - m)) .nil]⟩
    refine (Finset.sum_bij (fun m _ => f m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
      have hdrop_nl : (rightProductM ((basicRightFactorsM u).drop (k - m)) .nil).numLeaves +
          ((fs.take (k - m)).map BinaryTree.numLeaves).sum = s + 2 := by
        rw [numLeaves_rightProductM, BinaryTree.numLeaves, hbf_eq, ← List.map_drop, List.map_map]
        have hmap1 :
            List.map ((fun p : MFBT × Bool => p.1.numLeaves) ∘ (·, false)) (fs.drop (k - m)) =
              (fs.drop (k - m)).map BinaryTree.numLeaves := rfl
        have htd := congrArg (fun l => (l.map BinaryTree.numLeaves).sum)
          (List.take_append_drop (k - m) fs)
        rw [List.map_append, List.sum_append] at htd
        rw [hmap1]; omega
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff, Sneg, f]
      refine ⟨⟨⟨by omega, by omega⟩, by simp [List.length_take, hlen_fs]; omega,
        by simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
           omega⟩, ?_⟩
      rw [rightProductUnmarkedLast_append_singleton, List.map_take, ← hbf_eq,
        ← rightProductM_append, List.take_append_drop, rightProductM_basicRightFactorsM]
    · intro m₁ hm₁ m₂ hm₂ hEq
      have hm₁' := Finset.mem_Icc.mp hm₁; have hm₂' := Finset.mem_Icc.mp hm₂
      have h1 := congrArg Sigma.fst hEq; dsimp only [f] at h1; omega
    · rintro ⟨r, ts⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff, Sneg] at hx
      rcases hx with ⟨⟨⟨hr1, hr2⟩, hts_len, hts_sum⟩, hpi⟩
      have hts_ne : ts ≠ [] := fun h => by simp [h] at hts_len; omega
      rw [rightProductUnmarkedLast_eq_dropLast_getLast hts_ne,
        lem_right_all_factorizations] at hpi
      rcases hpi with ⟨m', hm'_le, htake, hbase⟩
      have hlen_dl : ts.dropLast.length = r - 1 := by simp [hts_len]
      have hm'_eq : m' = r - 1 := by
        have := congrArg List.length htake
        simp only [List.length_map, List.length_take, hlen_dl] at this
        omega
      subst hm'_eq
      have htake_eq : ts.dropLast = fs.take (r - 1) := by
        apply map_false_injective; dsimp only
        rw [htake, hbf_eq, ← List.map_take]
      refine ⟨k + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [f, show k + 1 - (k + 1 - r) = r by omega, show k - (k + 1 - r) = r - 1 by omega]
      congr 1
      rw [← List.dropLast_append_getLast hts_ne, htake_eq, hbase]
    · intro m _
      simp only [f, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        hbf_eq, ← List.map_take]
      congr 2
      rw [List.map_map]; rfl
  have hA_sum :
      (∑ x ∈ Sneg with rightProductLastCmul x.2 = u,
          (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) = 0 := by
    have hfilter : Sneg.filter (fun x => rightProductLastCmul x.2 = u) = ∅ := by
      ext ⟨r, ts⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff,
        Finset.notMem_empty, iff_false, not_and, Sneg]
      intro hmem hpi
      have h2 : 2 ≤ ts.length := by have := hmem.1.1; omega
      rcases exists_append_two_of_two_le_length ts h2 with ⟨gs, t₁, t₀, rfl⟩
      rw [rightProductLastCmul_append_two] at hpi
      have hmem_bf : (t₁, true) ∈ basicRightFactorsM u := by
        rw [← hpi, basicRightFactorsM_rightProductM]; simp
      have hf := hfalse (t₁, true) hmem_bf
      simp at hf
    rw [hfilter, Finset.sum_empty]
  rw [hpos_sum, hid_sum, hA_sum, add_zero]
  exact (muMFBT_recursion u hfalse hk_ge).symm

private theorem coeff_balance_marked {s : ℕ} {u : MFBT}
    (hu : u ∈ markedTreesOfLeaves (s + 2))
    (hnfalse : ¬ ∀ p ∈ basicRightFactorsM u, p.2 = false) :
    let Spos := (Finset.Icc 1 (s + 1)).sigma fun r => treeLists r (s + 1)
    let Sneg := (Finset.Icc 2 (s + 2)).sigma fun r => treeLists r (s + 2)
    (∑ x ∈ Spos with rightProductM (x.2.map (·, false)) .nil = u,
        (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) -
      (∑ x ∈ Sneg with rightProductUnmarkedLast x.2 = u,
        (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) +
      (∑ x ∈ Sneg with rightProductLastCmul x.2 = u,
        (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) = muMFBT u := by
  intro Spos Sneg
  have hu_len : u.numLeaves = s + 2 := (mem_markedTreesOfLeaves_iff (s + 2) u).mp hu
  rcases exists_cmul_split_of_not_forall_false u hnfalse with ⟨fs₀, t₁, t₀, hu_eq⟩
  set k := fs₀.length + 1
  have hsum_nl : (fs₀.map BinaryTree.numLeaves).sum + t₁.numLeaves + t₀.numLeaves = s + 2 := by
    rw [← numLeaves_rightProductM_cmul fs₀ t₁ t₀, ← hu_eq, hu_len]
  have hk_le : k + 1 ≤ s + 2 := by
    have := length_le_sum_numLeaves fs₀
    have := t₁.numLeaves_pos; have := t₀.numLeaves_pos; omega
  have hbf_u : basicRightFactorsM u =
    fs₀.map (·, false) ++ (t₁, true) :: basicRightFactorsM t₀ := by
    rw [hu_eq, basicRightFactorsM_rightProductM]; simp
  have hpos_sum :
      (∑ x ∈ Spos with rightProductM (x.2.map (·, false)) .nil = u,
          (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) = 0 := by
    have hfilter : Spos.filter (fun x => rightProductM (x.2.map (·, false)) .nil = u) = ∅ := by
      ext ⟨r, ts⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff,
        Finset.notMem_empty, iff_false, not_and, Spos]
      intro _ hpi
      apply hnfalse; intro p hp
      have hbf_ts : basicRightFactorsM u = ts.map (·, false) := by
        rw [← hpi, basicRightFactorsM_rightProductM, basicRightFactorsM_nil, List.append_nil]
      rw [hbf_ts, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩; rfl
    rw [hfilter, Finset.sum_empty]
  have hid_sum :
      (∑ x ∈ Sneg with rightProductUnmarkedLast x.2 = u,
          (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) =
        ∑ m ∈ Finset.Icc 1 (k - 1),
          (((fs₀.take (k - m)).map muMFBT).prod *
            muMFBT (rightProductM (((fs₀.drop (k - m)).map (·, false)) ++ [(t₁, true)]) t₀)) /
              ((k + 1 - m).factorial : ℚ) := by
    let f : ℕ → Σ _ : ℕ, List MFBT := fun m =>
      ⟨k + 1 - m, fs₀.take (k - m) ++
        [rightProductM (((fs₀.drop (k - m)).map (·, false)) ++ [(t₁, true)]) t₀]⟩
    refine (Finset.sum_bij (fun m _ => f m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
      have hnl : ((fs₀.take (k - m)).map BinaryTree.numLeaves).sum +
          (rightProductM (((fs₀.drop (k - m)).map (·, false)) ++ [(t₁, true)]) t₀).numLeaves =
          s + 2 := by
        rw [numLeaves_rightProductM_cmul]
        have htd := congrArg (fun l => (l.map BinaryTree.numLeaves).sum)
          (List.take_append_drop (k - m) fs₀)
        rw [List.map_append, List.sum_append] at htd; omega
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff, Sneg, f]
      refine ⟨⟨⟨by omega, by omega⟩, by simp [List.length_take]; omega,
        by simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
           exact hnl⟩, ?_⟩
      rw [rightProductUnmarkedLast_append_singleton, ← rightProductM_append,
        ← List.append_assoc, ← List.map_append, List.take_append_drop, ← hu_eq]
    · intro m₁ hm₁ m₂ hm₂ hEq
      have hm₁' := Finset.mem_Icc.mp hm₁; have hm₂' := Finset.mem_Icc.mp hm₂
      have h1 := congrArg Sigma.fst hEq; dsimp only [f] at h1; omega
    · rintro ⟨r, ts⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff, Sneg] at hx
      rcases hx with ⟨⟨⟨hr1, hr2⟩, hts_len, hts_sum⟩, hpi⟩
      have hts_ne : ts ≠ [] := fun h => by simp [h] at hts_len; omega
      rw [rightProductUnmarkedLast_eq_dropLast_getLast hts_ne,
        lem_right_all_factorizations] at hpi
      rcases hpi with ⟨m', hm'_le, htake, hbase⟩
      have hlen_dl : ts.dropLast.length = r - 1 := by simp [hts_len]
      have hm'_eq : m' = r - 1 := by
        have := congrArg List.length htake
        simp only [List.length_map, List.length_take, hlen_dl] at this; omega
      subst hm'_eq
      have hr1_le : r - 1 ≤ fs₀.length := by
        by_contra hgt
        push Not at hgt
        have hmem_take : (t₁, true) ∈ (basicRightFactorsM u).take (r - 1) := by
          rw [hbf_u, List.take_append, List.take_of_length_le (by simp; omega)]
          rw [show r - 1 - (fs₀.map (·, false)).length = (r - 2 - fs₀.length) + 1 by simp; omega]
          simp
        rw [← htake, List.mem_map] at hmem_take
        rcases hmem_take with ⟨_, _, hfalse'⟩; simp at hfalse'
      have htake_eq : ts.dropLast = fs₀.take (r - 1) := by
        apply map_false_injective; dsimp only
        rw [htake, hbf_u, List.take_append_of_le_length (by simp; omega), ← List.map_take]
      have hbase_eq : ts.getLast hts_ne =
          rightProductM (((fs₀.drop (r - 1)).map (·, false)) ++ [(t₁, true)]) t₀ := by
        rw [hbase, hbf_u, List.drop_append,
          show r - 1 - (fs₀.map (·, false)).length = 0 by simp; omega, List.drop_zero,
          ← List.map_drop, ← List.singleton_append, ← List.append_assoc, rightProductM_append,
          rightProductM_basicRightFactorsM]
      refine ⟨k + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [f, show k + 1 - (k + 1 - r) = r by omega, show k - (k + 1 - r) = r - 1 by omega]
      congr 1
      rw [← List.dropLast_append_getLast hts_ne, htake_eq, hbase_eq]
    · intro m _
      simp only [f, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  have hA_sum :
      (∑ x ∈ Sneg with rightProductLastCmul x.2 = u,
          (x.2.map muMFBT).prod / (x.1.factorial : ℚ)) =
        ((fs₀.map muMFBT).prod * muMFBT t₁ * muMFBT t₀) / ((k + 1).factorial : ℚ) := by
    have hfilter : Sneg.filter (fun x => rightProductLastCmul x.2 = u) =
        {⟨k + 1, fs₀ ++ [t₁, t₀]⟩} := by
      ext ⟨r, ts⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff,
        Finset.mem_singleton, Sigma.mk.injEq, Sneg]
      constructor
      · rintro ⟨⟨⟨hr1, hr2⟩, hts_len, _⟩, hpi⟩
        have h2 : 2 ≤ ts.length := by omega
        rcases exists_append_two_of_two_le_length ts h2 with ⟨gs, t₁', t₀', rfl⟩
        rw [rightProductLastCmul_append_two] at hpi
        have hbf_eq : basicRightFactorsM (rightProductM (gs.map (·, false) ++ [(t₁', true)]) t₀') =
            basicRightFactorsM u := congrArg basicRightFactorsM hpi
        rw [basicRightFactorsM_rightProductM, hbf_u] at hbf_eq
        simp only [List.append_assoc, List.singleton_append] at hbf_eq
        rcases split_cmul_list_unique (gs.map (·, false)) (fs₀.map (·, false)) t₁' t₁
          (basicRightFactorsM t₀') (basicRightFactorsM t₀)
          (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl)
          (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl)
          hbf_eq with ⟨hgs, ht₁', ht₀'⟩
        have hgs_eq : gs = fs₀ := map_false_injective hgs
        have ht₀_eq : t₀' = t₀ := by
          simpa using congrArg (fun l => rightProductM l .nil) ht₀'
        have hr_eq : r = k + 1 := by
          have hlen1 := congrArg List.length hgs_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at hts_len
          omega
        refine ⟨hr_eq, heq_of_eq ?_⟩
        rw [hgs_eq, ht₁', ht₀_eq]
      · rintro ⟨rfl, hts⟩
        cases hts
        refine ⟨⟨⟨by omega, by omega⟩, by simp [k],
          by simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
               List.sum_cons, List.sum_nil, add_zero]; omega⟩, ?_⟩
        rw [rightProductLastCmul_append_two, ← hu_eq]
    rw [hfilter, Finset.sum_singleton]
    dsimp only
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, mul_assoc]
  rw [hpos_sum, hid_sum, hA_sum, zero_sub, neg_add_eq_sub]
  conv_rhs => rw [hu_eq]
  exact (muMFBT_cmul_recursion fs₀ t₁ t₀).symm

/-! ## 3. Theorem 3 and Lemma 8.1 -/

private theorem sum_Icc_smul_treeLists {a b total s : ℕ} (lam : Fin n → ℂ)
    (G : ℕ → FormalSeries n) (π : List MFBT → MFBT)
    (hπ : ∀ x ∈ (Finset.Icc a b).sigma (fun r => treeLists r total),
      π x.2 ∈ markedTreesOfLeaves s)
    (F : ℕ → List ℕ → FormalSeries n)
    (hF : ∀ r ∈ Finset.Icc a b,
      (∑ cs ∈ comps 1 r total, F r cs) =
        ∑ ts ∈ treeLists r total, ((ts.map muMFBT).prod : ℂ) • opQMarked lam (π ts) G) :
    (∑ r ∈ Finset.Icc a b, (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r total, F r cs) =
      ∑ u ∈ markedTreesOfLeaves s,
        ((∑ x ∈ (Finset.Icc a b).sigma (fun r => treeLists r total) with π x.2 = u,
            (x.2.map muMFBT).prod / (x.1.factorial : ℚ) : ℚ) : ℂ) •
          opQMarked lam u G := by
  have h1 :
      (∑ r ∈ Finset.Icc a b, (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r total, F r cs) =
        ∑ x ∈ (Finset.Icc a b).sigma (fun r => treeLists r total),
          (((x.2.map muMFBT).prod / (x.1.factorial : ℚ) : ℚ) : ℂ) •
            opQMarked lam (π x.2) G := by
    symm
    rw [Finset.sum_sigma]
    symm
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hF r hr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ts _ => ?_
    rw [smul_smul]
    congr 1
    dsimp only
    rw [Rat.cast_div, Rat.cast_natCast, one_div, div_eq_mul_inv, mul_comm]
  rw [h1]
  exact sum_smul_opQMarked_fiberwise lam G ((Finset.Icc a b).sigma (fun r => treeLists r total))
    (markedTreesOfLeaves s) (fun x => π x.2) hπ
    (fun x => (x.2.map muMFBT).prod / (x.1.factorial : ℚ))

/-- **Theorem 3** (`\label{theo:NF_ndof}`, eq. `(\ref{Lam=muQ})`) and **Lemma 8.1**
(`\label{lem:muQ}`, eq. `(\ref{Lambda=sum})`, `hamcomb05.tex:502-509, 1159-1166`):
for every $s \ge 1$, the recursive $s$-linear operator $\Lambda_s^{\mathrm{true}}$ expands over
marked full binary trees with $s$ leaves as
$$\Lambda_s = \sum_{t \in \mathcal{T}_s^\circ} \mu_t Q[t].$$ -/
theorem opLambdaTrue_eq_sum_mu_opQ (lam : Fin n → ℂ) {s : ℕ} (hs : 1 ≤ s)
    (G : ℕ → FormalSeries n) :
    opLambdaTrue lam s G =
      ∑ t ∈ markedTreesOfLeaves s, (muMFBT t : ℂ) • opQMarked lam t G := by
  induction s using Nat.strong_induction_on generalizing G with
  | ind N ih =>
    rcases N with _ | _ | s
    · omega
    · simp [opLambdaTrue_one]
    · clear hs
      have ih' : ∀ c, 1 ≤ c → c < s + 2 → ∀ G',
          opLambdaTrue lam c G' =
            ∑ t ∈ markedTreesOfLeaves c, (muMFBT t : ℂ) • opQMarked lam t G' :=
        fun c hc1 hc2 G' => ih c hc2 hc1 G'
      rw [opLambdaTrue_succ_succ_add]
      have hsplit2 :
          (∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 2),
              nestOpBLast lam (opLambdaTrue lam) (fun k G' =>
                (opA lam - (LinearMap.id : FormalSeries n →ₗ[ℂ] FormalSeries n))
                  (opLambdaTrue lam k G')) cs G) =
            (∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 2),
                nestOpBLast lam (opLambdaTrue lam)
                  (fun k G' => opA lam (opLambdaTrue lam k G')) cs G) -
              (∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 2),
                nestOpBLast lam (opLambdaTrue lam) (opLambdaTrue lam) cs G) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← smul_sub, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun cs _ => ?_)
        simpa [LinearMap.sub_apply, LinearMap.id_apply] using
          nestOpBLast_sub_right lam (opLambdaTrue lam)
            (fun k G' => opA lam (opLambdaTrue lam k G')) (opLambdaTrue lam) cs G
      rw [hsplit2]
      have hpos_eq := sum_Icc_smul_treeLists (a := 1) (b := s + 1) (total := s + 1)
        (s := s + 2) lam G (fun ts => rightProductM (ts.map (·, false)) .nil)
        (fun ⟨r, ts⟩ hx => by
          simp only [Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff] at hx
          rw [mem_markedTreesOfLeaves_iff, numLeaves_rightProductM_unmarked, hx.2.2,
            BinaryTree.numLeaves])
        (fun _ cs => nestOpBLast lam (opLambdaTrue lam) (fun _ G' => G' 0) (cs ++ [1]) G)
        fun r hr => by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [← sum_comps_treesOfLengths]
          refine Finset.sum_congr rfl fun cs hcs => ?_
          rcases (mem_comps_iff 1 r (s + 1) cs).mp hcs with ⟨hlen, hsum, hmin⟩
          exact nestOpBLast_marked_one_eq_sum lam ih' cs (fun h => by simp [h] at hlen; omega)
            (fun c hc => ⟨hmin c hc, by
              have := mem_list_add_mul_le_sum_local hmin hc; omega⟩) G
      have hid_eq := sum_Icc_smul_treeLists (a := 2) (b := s + 2) (total := s + 2)
        (s := s + 2) lam G rightProductUnmarkedLast
        (fun ⟨r, ts⟩ hx => by
          simp only [Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff] at hx
          have hne : ts ≠ [] := fun h => by simp [h] at hx
          have hdl := congrArg (fun l => (l.map BinaryTree.numLeaves).sum)
            (List.dropLast_append_getLast hne)
          simp only [List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton] at hdl
          rw [mem_markedTreesOfLeaves_iff, rightProductUnmarkedLast_eq_dropLast_getLast hne,
            numLeaves_rightProductM_unmarked]
          omega)
        (fun _ cs => nestOpBLast lam (opLambdaTrue lam) (opLambdaTrue lam) cs G)
        fun r hr => by
          have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [← sum_comps_treesOfLengths]
          refine Finset.sum_congr rfl fun cs hcs => ?_
          rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
          exact nestOpBLast_marked_eq_sum lam ih' cs (fun h => by simp [h] at hlen; omega)
            (fun c hc => ⟨hmin c hc, by
              have := mem_list_add_mul_le_sum_local hmin hc; omega⟩) G
      have hA_eq := sum_Icc_smul_treeLists (a := 2) (b := s + 2) (total := s + 2)
        (s := s + 2) lam G rightProductLastCmul
        (fun ⟨r, ts⟩ hx => by
          simp only [Finset.mem_sigma, Finset.mem_Icc, mem_treeLists_iff] at hx
          have h2 : 2 ≤ ts.length := by have := hx.1.1; omega
          rcases exists_append_two_of_two_le_length ts h2 with ⟨fs, t₁, t₀, rfl⟩
          rw [mem_markedTreesOfLeaves_iff, rightProductLastCmul_append_two,
            numLeaves_rightProductM_cmul]
          simpa [List.map_append, List.sum_append, add_assoc] using hx.2.2)
        (fun _ cs => nestOpBLast lam (opLambdaTrue lam)
          (fun k G' => opA lam (opLambdaTrue lam k G')) cs G)
        fun r hr => by
          have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [← sum_comps_treesOfLengths]
          refine Finset.sum_congr rfl fun cs hcs => ?_
          rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
          exact nestOpBLast_marked_opA_eq_sum lam ih' cs (by omega)
            (fun c hc => ⟨hmin c hc, by
              have := mem_list_add_mul_le_sum_local hmin hc; omega⟩) G
      rw [hpos_eq, hid_eq, hA_eq, ← add_sub_assoc, add_sub_right_comm, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← sub_smul, ← add_smul, ← Rat.cast_sub, ← Rat.cast_add]
      congr 2
      by_cases hfalse : ∀ p ∈ basicRightFactorsM u, p.2 = false
      · exact coeff_balance_unmarked hu hfalse
      · exact coeff_balance_marked hu hfalse

/-! ## 4. Explicit Low-Order Formulas (`hamcomb05.tex:420-434`) -/

private theorem comps_1_2_2 : comps 1 2 2 = {[1, 1]} := by
  ext l; rw [mem_comps_iff]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp; omega

private theorem comps_1_2_3 : comps 1 2 3 = {[1, 2], [2, 1]} := by
  ext l; rw [mem_comps_iff]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp; omega

private theorem comps_1_3_3 : comps 1 3 3 = {[1, 1, 1]} := by
  ext l; rw [mem_comps_iff]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> simp; omega

/-- Explicit formula for $\Lambda_2^{\mathrm{true}}$ (`hamcomb05.tex:423-424`). -/
theorem opLambdaTrue_two (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opLambdaTrue lam 2 G =
      (1 / 2 : ℂ) • poissonBracket (opB lam (G 0)) (G 1) +
        (1 / 2 : ℂ) • poissonBracket (opB lam (G 0)) (opA lam (G 1)) := by
  rw [opLambdaTrue_succ_succ_add lam 0 G]
  simp only [Finset.Icc_self, Finset.sum_singleton, comps_one, le_rfl, ↓reduceIte, comps_1_2_2,
    List.singleton_append, nestOpBLast_cons_cons, nestOpBLast_singleton, opLambdaTrue_one,
    LinearMap.sub_apply, LinearMap.id_apply, zero_add, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat]
  rw [poissonBracket_sub_right]
  module

/-- Explicit 8-term formula for $\Lambda_3^{\mathrm{true}}$ (`hamcomb05.tex:425-434`). -/
theorem opLambdaTrue_three (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opLambdaTrue lam 3 G =
      (1 / 4 : ℂ) • poissonBracket (opB lam (poissonBracket (opB lam (G 0)) (G 1))) (G 2) +
      (1 / 12 : ℂ) • poissonBracket (opB lam (G 0)) (poissonBracket (opB lam (G 1)) (G 2)) +
      (1 / 4 : ℂ) •
        poissonBracket (opB lam (poissonBracket (opB lam (G 0)) (opA lam (G 1)))) (G 2) +
      (1 / 4 : ℂ) •
        poissonBracket (opB lam (poissonBracket (opB lam (G 0)) (G 1))) (opA lam (G 2)) -
      (1 / 12 : ℂ) •
        poissonBracket (opB lam (G 0)) (poissonBracket (opB lam (G 1)) (opA lam (G 2))) +
      (1 / 4 : ℂ) •
        poissonBracket (opB lam (G 0)) (opA lam (poissonBracket (opB lam (G 1)) (G 2))) +
      (1 / 4 : ℂ) •
        poissonBracket (opB lam (poissonBracket (opB lam (G 0)) (opA lam (G 1))))
          (opA lam (G 2)) +
      (1 / 4 : ℂ) •
        poissonBracket (opB lam (G 0)) (opA lam (poissonBracket (opB lam (G 1)) (opA lam (G 2))))
          := by
  rw [opLambdaTrue_succ_succ_add lam 1 G]
  rw [show Finset.Icc 1 (1 + 1) = {1, 2} from by decide, Finset.sum_pair (by decide),
    show Finset.Icc 2 (1 + 2) = {2, 3} from by decide, Finset.sum_pair (by decide)]
  rw [comps_one, ite_eq_left_iff.mpr (by omega), comps_1_2_2, comps_1_2_3, comps_1_3_3]
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide),
    Finset.sum_singleton]
  simp only [List.cons_append, List.nil_append, nestOpBLast_cons_cons, nestOpBLast_singleton,
    opLambdaTrue_one, opLambdaTrue_two, LinearMap.sub_apply, LinearMap.id_apply, zero_add,
    one_add_one_eq_two, Nat.factorial_one, Nat.factorial_two,
    show (3 : ℕ).factorial = 6 from rfl, Nat.cast_one, Nat.cast_ofNat]
  simp only [map_add, map_smul, poissonBracket_add_left, poissonBracket_smul_left,
    poissonBracket_add_right, poissonBracket_sub_right, poissonBracket_smul_right]
  module

/-! ## 5. Unconditional Normal Form Expansion: Equation (2.7) -/

/-- **Equation (2.7)** (`\label{Nm=sumsum}`, `hamcomb05.tex:412-416`) in terms of the recursive
operators $\Lambda_s^{\mathrm{true}}$: for all $m \ge 3$,
$$N_m = \sum_{s=1}^{m-2} \sum_{j_1+\cdots+j_s = m-2+2s}
  \mathcal{A}\Lambda_s^{\mathrm{true}}(H_{j_1}, \ldots, H_{j_s}).$$ -/
theorem eq_Nm_sumsum_opLambda (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    NNorm lam H m =
      ∑ s ∈ Finset.Icc 1 (m - 2), ∑ js ∈ comps 3 s (m - 2 + 2 * s),
        opA lam (opLambdaTrue lam s (fun i => homPart (js.getD i 0) H)) := by
  rw [(lem_Lambda_true lam H hm).2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [homEval_eq, map_sum]

/-- **Equation (2.7)** (`\label{Nm=sumsum}`, `hamcomb05.tex:412-416`) combined with **Theorem
3**: for all $m \ge 3$,
$$N_m = \sum_{s=1}^{m-2} \sum_{j_1+\cdots+j_s = m-2+2s} \sum_{t \in \mathcal{T}_s^\circ}
  \mu_t\, \mathcal{A} Q[t](H_{j_1}, \ldots, H_{j_s}).$$ -/
theorem eq_Nm_sumsum (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    NNorm lam H m =
      ∑ s ∈ Finset.Icc 1 (m - 2), ∑ js ∈ comps 3 s (m - 2 + 2 * s),
        ∑ t ∈ markedTreesOfLeaves s,
          (muMFBT t : ℂ) • opA lam (opQMarked lam t (fun i => homPart (js.getD i 0) H)) := by
  rw [eq_Nm_sumsum_opLambda lam H hm]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun js _ => ?_
  rw [opLambdaTrue_eq_sum_mu_opQ lam (Finset.mem_Icc.mp hs).1, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul]

/-- Homogeneous-evaluation (`homEval`) form of Equation (2.7). -/
theorem eq_Nm_sumsum_homEval (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    NNorm lam H m =
      ∑ s ∈ Finset.Icc 1 (m - 2), ∑ t ∈ markedTreesOfLeaves s,
        (muMFBT t : ℂ) • opA lam (homEval (opQMarked lam t) H s (m - 2 + 2 * s)) := by
  rw [eq_Nm_sumsum lam H hm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [homEval_eq, map_sum, Finset.smul_sum]

/-- Degree-$m$ homogeneous part of the assembled Birkhoff normal form `NNormSeries` expanded over
marked binary trees (`\label{Nm=sumsum}`, Theorem 3). -/
theorem homPart_NNormSeries_eq_sumsum (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ}
    (hm : 3 ≤ m) :
    homPart m (NNormSeries lam H) =
      ∑ s ∈ Finset.Icc 1 (m - 2), ∑ js ∈ comps 3 s (m - 2 + 2 * s),
        ∑ t ∈ markedTreesOfLeaves s,
          (muMFBT t : ℂ) • opA lam (opQMarked lam t (fun i => homPart (js.getD i 0) H)) := by
  rw [homPart_NNormSeries, eq_Nm_sumsum lam H hm]

end

end Papers.arxiv_2605_02839
