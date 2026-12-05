module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod

/-!
# Floyd Transition and Round-Local Rank Bijection

This module formalizes the combinatorial definitions and round-local rank bijection
from Section 4 of Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler"*
(`arXiv:2607.14302v1`):

1. The finite set `kSubsets n k` of $k$-element subsets of $[n] = \{0, \dots, n - 1\}$ and the
   deterministic complement bijection `complKSubsetsEquiv : kSubsets n k ≃ kSubsets n (n - k)`.
2. The zero-based order-statistic rank `setRank A x = |{y ∈ A : y < x}|`, its strict monotonicity
   and order-equivalence `setRankEquiv : A ≃ Fin A.card` with inverse `unrankSet`, and the
   collision-branch rank invariance `setRank_insert_of_gt`.
3. The Floyd set transition `floydTransition j S t` inserting $j$ on a collision $t \in S$ and
   inserting $t$ otherwise, together with its cardinality and rank bounds.
4. The explicit local inverse `floydInverseSet j S' t` and the round-local Floyd rank bijection
   `floydRankEquiv : kSubsets j (r - 1) × Fin (j + 1) ≃ kSubsets (j + 1) r × Fin r`, together
   with the associated counting identity $\binom{j}{r - 1}(j + 1) = \binom{j + 1}{r} r$.

## Main declarations

* `Papers.arxiv_2607_14302.kSubsets`: the finset of $k$-subsets of $[n]$.
* `Papers.arxiv_2607_14302.complKSubsetsEquiv`: the complement bijection between
  $k$-subsets and $(n - k)$-subsets of $[n]$.
* `Papers.arxiv_2607_14302.setRank`: zero-based rank
  $\mathrm{rank}_A(x) = |\{y \in A : y < x\}|$.
* `Papers.arxiv_2607_14302.setRankEquiv`: bijection between a finite set
  $A \subseteq \mathbb{N}$ and `Fin A.card` given by zero-based rank.
* `Papers.arxiv_2607_14302.unrankSet`: the element of $A$ with a given zero-based rank.
* `Papers.arxiv_2607_14302.floydTransition`: the single-round Floyd set transition
  $F(S, t)$.
* `Papers.arxiv_2607_14302.floydInverseSet`: the round-local inverse set recovery map.
* `Papers.arxiv_2607_14302.floydRankEquiv`: the round-local Floyd rank bijection
  $\Phi_{j,r}$.
* `Papers.arxiv_2607_14302.choose_pred_mul_succ_eq`: the counting identity
  $\binom{j}{r - 1}(j + 1) = \binom{j + 1}{r} r$.

## Source correspondence

* `sec:floyd` / Eq. (12): `setRank`, `setRankEquiv`, `unrankSet`, `setRank_insert_of_gt`.
* `eq:floyd-transition` / Eq. (13)–(14): `floydTransition`, `floydTransition_mem_kSubsets`,
  `setRank_floydTransition_lt`, `setRank_floydTransition_of_mem`.
* `thm:local-bijection` / `eq:local-bijection` / `eq:local-inverse`: `floydInverseSet`,
  `floydInverseSet_mem_kSubsets`, `floydRankEquiv`.
* `eq:counting-identity` / Eq. (17): `choose_pred_mul_succ_eq`.
-/

public section

namespace Papers.arxiv_2607_14302

/-! ### 1. $k$-subsets of $[n]$ and the complement bijection -/

/-- The finite family $\binom{[n]}{k}$ of $k$-element subsets of $[n] = \{0, \dots, n - 1\}$. -/
def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powersetCard k

/-- Definitional expansion of `kSubsets`. -/
theorem kSubsets_def (n k : ℕ) : kSubsets n k = (Finset.range n).powersetCard k := by
  rfl

/-- A finset `S` belongs to `kSubsets n k` if and only if `S ⊆ Finset.range n` and `S.card = k`. -/
@[simp, grind =]
theorem mem_kSubsets {n k : ℕ} {S : Finset ℕ} :
    S ∈ kSubsets n k ↔ S ⊆ Finset.range n ∧ S.card = k :=
  Finset.mem_powersetCard

/-- The number of $k$-subsets of $[n]$ is $\binom{n}{k}$. -/
@[simp, grind =]
theorem card_kSubsets (n k : ℕ) : (kSubsets n k).card = n.choose k := by
  rw [kSubsets_def, Finset.card_powersetCard, Finset.card_range]

/-- The `Fintype.card` of the subtype `kSubsets n k` is $\binom{n}{k}$. -/
theorem fintype_card_kSubsets (n k : ℕ) : Fintype.card (kSubsets n k) = n.choose k := by
  rw [Fintype.card_coe, card_kSubsets]

private lemma sdiff_range_mem_kSubsets {n k : ℕ} {S : Finset ℕ}
    (hS : S ∈ kSubsets n k) :
    Finset.range n \ S ∈ kSubsets n (n - k) := by
  rcases mem_kSubsets.mp hS with ⟨hsub, hcard⟩
  rw [mem_kSubsets]
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]

private lemma sdiff_range_mem_kSubsets_symm {n k : ℕ} (h : k ≤ n) {S' : Finset ℕ}
    (hS' : S' ∈ kSubsets n (n - k)) :
    Finset.range n \ S' ∈ kSubsets n k := by
  rcases mem_kSubsets.mp hS' with ⟨hsub, hcard⟩
  rw [mem_kSubsets]
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard, Nat.sub_sub_self h]

/-- The deterministic complement bijection $S \mapsto [n] \setminus S$ between $k$-element subsets
and $(n - k)$-element subsets of $[n]$ for $k \le n$. -/
def complKSubsetsEquiv (n k : ℕ) (h : k ≤ n) : kSubsets n k ≃ kSubsets n (n - k) where
  toFun S := ⟨Finset.range n \ S.1, sdiff_range_mem_kSubsets S.2⟩
  invFun S' := ⟨Finset.range n \ S'.1, sdiff_range_mem_kSubsets_symm h S'.2⟩
  left_inv S := by
    ext x
    have hsub : S.1 ⊆ Finset.range n := (mem_kSubsets.mp S.2).1
    simp only [Finset.mem_sdiff]
    exact ⟨fun hx ↦ Classical.byContradiction fun hnx ↦ hx.2 ⟨hx.1, hnx⟩,
      fun hx ↦ ⟨hsub hx, fun hnx ↦ hnx.2 hx⟩⟩
  right_inv S' := by
    ext x
    have hsub : S'.1 ⊆ Finset.range n := (mem_kSubsets.mp S'.2).1
    simp only [Finset.mem_sdiff]
    exact ⟨fun hx ↦ Classical.byContradiction fun hnx ↦ hx.2 ⟨hx.1, hnx⟩,
      fun hx ↦ ⟨hsub hx, fun hnx ↦ hnx.2 hx⟩⟩

@[simp, grind =]
theorem complKSubsetsEquiv_apply (n k : ℕ) (h : k ≤ n) (S : kSubsets n k) :
    (complKSubsetsEquiv n k h S).1 = Finset.range n \ S.1 := by
  rfl

@[simp, grind =]
theorem complKSubsetsEquiv_symm_apply (n k : ℕ) (h : k ≤ n) (S' : kSubsets n (n - k)) :
    ((complKSubsetsEquiv n k h).symm S').1 = Finset.range n \ S'.1 := by
  rfl

/-! ### 2. Zero-based order-statistic rank and unranking -/

/-- The zero-based rank $\mathrm{rank}_A(x) = |\{y \in A : y < x\}|$ of $x$ with respect to a
finite subset $A \subseteq \mathbb{N}$. -/
def setRank (A : Finset ℕ) (x : ℕ) : ℕ :=
  (A.filter (· < x)).card

/-- Definitional expansion of `setRank`. -/
theorem setRank_def (A : Finset ℕ) (x : ℕ) : setRank A x = (A.filter (· < x)).card := by
  rfl

/-- For every element $x \in A$, its zero-based rank satisfies $\mathrm{rank}_A(x) < |A|$. -/
theorem setRank_lt_card {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) : setRank A x < A.card := by
  rw [setRank_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset (· < x) A, ?_⟩
  intro h
  have hx' : x ∈ A.filter (· < x) := h.symm ▸ hx
  rw [Finset.mem_filter] at hx'
  exact Nat.lt_irrefl x hx'.2

/-- Zero-based rank is strictly monotone on $A$. -/
theorem setRank_strictMonoOn (A : Finset ℕ) : StrictMonoOn (setRank A) (A : Set ℕ) := by
  intro x hx y _ hxy
  rw [setRank_def, setRank_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, Nat.lt_trans hz.2 hxy⟩
  · intro h
    have hx_in : x ∈ A.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    have hx_lt : x ∈ A.filter (· < x) := h ▸ hx_in
    rw [Finset.mem_filter] at hx_lt
    exact Nat.lt_irrefl x hx_lt.2

/-- Zero-based rank is injective on $A$. -/
theorem setRank_injOn (A : Finset ℕ) : Set.InjOn (setRank A) (A : Set ℕ) :=
  (setRank_strictMonoOn A).injOn

/-- Inserting an element $j \ge t$ into a finite set $S$ does not alter the zero-based rank
of $t$. -/
theorem setRank_insert_of_le {S : Finset ℕ} {j t : ℕ} (ht : t ≤ j) :
    setRank (insert j S) t = setRank S t := by
  rw [setRank_def, setRank_def, Finset.filter_insert]
  split_ifs with h
  · omega
  · rfl

/-- Collision-branch rank invariance: if $j$ is strictly greater than every element of $S$, then for
any $t \in S$, inserting $j$ into $S$ preserves the zero-based rank of $t$. -/
theorem setRank_insert_of_gt {S : Finset ℕ} {j t : ℕ} (hS : ∀ x ∈ S, x < j) (ht : t ∈ S) :
    setRank (insert j S) t = setRank S t :=
  setRank_insert_of_le (Nat.le_of_lt (hS t ht))

private lemma strictMono_fin_add_le {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (a k : ℕ) (hak : a + k < n) :
    (f ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a k) hak⟩).val + k ≤ (f ⟨a + k, hak⟩).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hak' : a + k < n := Nat.lt_of_succ_lt hak
    have h1 := ih hak'
    have hlt : (⟨a + k, hak'⟩ : Fin n) < ⟨a + (k + 1), hak⟩ := by
      change a + k < a + (k + 1)
      omega
    have h2 : (f ⟨a + k, hak'⟩).val < (f ⟨a + (k + 1), hak⟩).val := hf hlt
    omega

private lemma strictMono_fin_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (d : Fin n) :
    f d = d := by
  rcases d with ⟨d, hd⟩
  ext
  have hlow : d ≤ (f ⟨d, hd⟩).val := by
    have h0 := strictMono_fin_add_le hf 0 d (by omega)
    have heq : (⟨0 + d, by omega⟩ : Fin n) = ⟨d, hd⟩ := by
      ext
      exact Nat.zero_add d
    rw [heq] at h0
    omega
  have hhigh : (f ⟨d, hd⟩).val ≤ d := by
    have hk : d + (n - 1 - d) < n := by omega
    have h1 := strictMono_fin_add_le hf d (n - 1 - d) hk
    have h2 : (f ⟨d + (n - 1 - d), hk⟩).val < n := (f _).isLt
    omega
  exact Nat.le_antisymm hhigh hlow

private lemma setRank_orderIsoOfFin (A : Finset ℕ) (d : Fin A.card) :
    setRank A (A.orderIsoOfFin rfl d).1 = d.val := by
  let f : Fin A.card → Fin A.card := fun i ↦
    ⟨setRank A (A.orderIsoOfFin rfl i).1, setRank_lt_card (A.orderIsoOfFin rfl i).2⟩
  have hf : StrictMono f := by
    intro i j hij
    change setRank A (A.orderIsoOfFin rfl i).1 < setRank A (A.orderIsoOfFin rfl j).1
    exact setRank_strictMonoOn A (A.orderIsoOfFin rfl i).2 (A.orderIsoOfFin rfl j).2
      ((A.orderIsoOfFin rfl).strictMono hij)
  exact congrArg Fin.val (strictMono_fin_id hf d)

/-- The bijection $x \mapsto \mathrm{rank}_A(x)$ between a finite set $A \subseteq \mathbb{N}$ and
`Fin A.card`. -/
def setRankEquiv (A : Finset ℕ) : A ≃ Fin A.card where
  toFun x := ⟨setRank A x.1, setRank_lt_card x.2⟩
  invFun d := A.orderIsoOfFin rfl d
  left_inv x := by
    dsimp only
    let d := (A.orderIsoOfFin rfl).symm x
    have hx : A.orderIsoOfFin rfl d = x := (A.orderIsoOfFin rfl).apply_symm_apply x
    have hd : (⟨setRank A x.1, setRank_lt_card x.2⟩ : Fin A.card) = d := by
      ext
      simpa [hx] using setRank_orderIsoOfFin A d
    rw [hd, hx]
  right_inv d := by
    ext
    exact setRank_orderIsoOfFin A d

@[simp, grind =]
theorem coe_setRankEquiv (A : Finset ℕ) (x : A) :
    (setRankEquiv A x).val = setRank A x.1 := by
  rfl

/-- The unique element of $A$ having zero-based rank $d \in \{0, \dots, |A| - 1\}$. -/
def unrankSet (A : Finset ℕ) (d : Fin A.card) : ℕ :=
  ((setRankEquiv A).symm d).1

/-- Definitional expansion of `unrankSet`. -/
theorem unrankSet_def (A : Finset ℕ) (d : Fin A.card) :
    unrankSet A d = ((setRankEquiv A).symm d).1 := by
  rfl

/-- The unranked element of rank $d$ belongs to $A$. -/
theorem unrankSet_mem (A : Finset ℕ) (d : Fin A.card) : unrankSet A d ∈ A :=
  ((setRankEquiv A).symm d).2

@[simp, grind =]
theorem setRank_unrankSet (A : Finset ℕ) (d : Fin A.card) :
    setRank A (unrankSet A d) = d.val :=
  congrArg Fin.val ((setRankEquiv A).apply_symm_apply d)

@[simp, grind =]
theorem unrankSet_setRank {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    unrankSet A ⟨setRank A x, setRank_lt_card hx⟩ = x :=
  congrArg Subtype.val ((setRankEquiv A).symm_apply_apply ⟨x, hx⟩)

/-! ### 3. Floyd set transition -/

/-- The single-round Floyd set transition $F(S, t)$, inserting $j$ when $t \in S$ (collision branch)
and inserting $t$ when $t \notin S$. -/
def floydTransition (j : ℕ) (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  if t ∈ S then insert j S else insert t S

/-- Definitional expansion of `floydTransition`. -/
theorem floydTransition_def (j : ℕ) (S : Finset ℕ) (t : ℕ) :
    floydTransition j S t = if t ∈ S then insert j S else insert t S := by
  rfl

/-- The drawn element $t$ always belongs to the updated set `floydTransition j S t`. -/
theorem mem_floydTransition_self (j : ℕ) (S : Finset ℕ) (t : ℕ) :
    t ∈ floydTransition j S t := by
  rw [floydTransition_def]
  split_ifs with ht
  · exact Finset.mem_insert_of_mem ht
  · exact Finset.mem_insert_self t S

/-- If $S$ is an $(r - 1)$-subset of $[j]$ with $1 \le r$ and $t < j + 1$, then
`floydTransition j S t` is an $r$-subset of $[j + 1]$. -/
theorem floydTransition_mem_kSubsets {j r : ℕ} (hr : 1 ≤ r) {S : Finset ℕ}
    (hS : S ∈ kSubsets j (r - 1)) {t : ℕ} (ht : t < j + 1) :
    floydTransition j S t ∈ kSubsets (j + 1) r := by
  rcases mem_kSubsets.mp hS with ⟨hsub, hcard⟩
  have hsub' : S ⊆ Finset.range (j + 1) :=
    Finset.Subset.trans hsub (Finset.range_mono (Nat.le_succ j))
  have hj_not_mem : j ∉ S := fun hj ↦ Nat.lt_irrefl j (Finset.mem_range.mp (hsub hj))
  rw [mem_kSubsets, floydTransition_def]
  split_ifs with hmem
  · refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), hsub'⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hj_not_mem, hcard, Nat.sub_add_cancel hr]
  · refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr ht, hsub'⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hmem, hcard, Nat.sub_add_cancel hr]

/-- If $S$ is an $(r - 1)$-subset of $[j]$ with $1 \le r$ and $t < j + 1$, then
`floydTransition j S t` has cardinality $r$. -/
theorem card_floydTransition {j r : ℕ} (hr : 1 ≤ r) {S : Finset ℕ}
    (hS : S ∈ kSubsets j (r - 1)) {t : ℕ} (ht : t < j + 1) :
    (floydTransition j S t).card = r :=
  (mem_kSubsets.mp (floydTransition_mem_kSubsets hr hS ht)).2

/-- For $S \in \binom{[j]}{r - 1}$ with $1 \le r$ and $t < j + 1$, the recycled rank digit
$d = \mathrm{rank}_{F(S, t)}(t)$ satisfies $d < r$. -/
theorem setRank_floydTransition_lt {j r : ℕ} (hr : 1 ≤ r) {S : Finset ℕ}
    (hS : S ∈ kSubsets j (r - 1)) {t : ℕ} (ht : t < j + 1) :
    setRank (floydTransition j S t) t < r := by
  rw [← card_floydTransition hr hS ht]
  exact setRank_lt_card (mem_floydTransition_self j S t)

/-- In the collision branch $t \in S$, when every element of $S$ is strictly less than $j$, the
rank of $t$ in `floydTransition j S t` equals its rank in $S$. -/
theorem setRank_floydTransition_of_mem {j : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < j)
    {t : ℕ} (ht : t ∈ S) :
    setRank (floydTransition j S t) t = setRank S t := by
  rw [floydTransition_def]
  split_ifs
  exact setRank_insert_of_gt hS ht

/-! ### 4. Explicit local inverse and the Floyd rank bijection -/

/-- The round-local inverse set map recovering $S = S' \setminus \{j\}$ when $j \in S'$ and
$S = S' \setminus \{t\}$ when $j \notin S'$. -/
def floydInverseSet (j : ℕ) (S' : Finset ℕ) (t : ℕ) : Finset ℕ :=
  if j ∈ S' then S'.erase j else S'.erase t

/-- Definitional expansion of `floydInverseSet`. -/
theorem floydInverseSet_def (j : ℕ) (S' : Finset ℕ) (t : ℕ) :
    floydInverseSet j S' t = if j ∈ S' then S'.erase j else S'.erase t := by
  rfl

/-- For any $r$-subset $S'$ of $[j + 1]$ and any $t \in S'$, `floydInverseSet j S' t` is an
$(r - 1)$-subset of $[j]$. -/
theorem floydInverseSet_mem_kSubsets {j r : ℕ} {S' : Finset ℕ}
    (hS' : S' ∈ kSubsets (j + 1) r) {t : ℕ} (ht : t ∈ S') :
    floydInverseSet j S' t ∈ kSubsets j (r - 1) := by
  rcases mem_kSubsets.mp hS' with ⟨hsub, hcard⟩
  rw [mem_kSubsets, floydInverseSet_def]
  split_ifs with hj
  · refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.mem_erase] at hx
      have hlt : x < j + 1 := Finset.mem_range.mp (hsub hx.2)
      exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hx.1)
    · rw [Finset.card_erase_of_mem hj, hcard]
  · refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.mem_erase] at hx
      have hlt : x < j + 1 := Finset.mem_range.mp (hsub hx.2)
      have hne : x ≠ j := fun hxj ↦ hj (hxj ▸ hx.2)
      exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne)
    · rw [Finset.card_erase_of_mem ht, hcard]

/-- Left inverse property for the Floyd set transition: if all elements of $S$ are strictly less
than $j$, then `floydInverseSet j (floydTransition j S t) t = S`. -/
theorem floydInverseSet_floydTransition {j : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < j) (t : ℕ) :
    floydInverseSet j (floydTransition j S t) t = S := by
  have hj : j ∉ S := fun hmem ↦ Nat.lt_irrefl j (hS j hmem)
  rw [floydTransition_def, floydInverseSet_def]
  split_ifs with ht h1 h2
  · exact Finset.erase_insert hj
  · exfalso
    exact h1 (Finset.mem_insert_self j S)
  · rcases Finset.mem_insert.mp h2 with rfl | hmem
    · exact Finset.erase_insert hj
    · exact False.elim (hj hmem)
  · exact Finset.erase_insert ht

/-- Right inverse property for the Floyd set transition: for any $t \in S'$,
`floydTransition j (floydInverseSet j S' t) t = S'`. -/
theorem floydTransition_floydInverseSet {j : ℕ} {S' : Finset ℕ} {t : ℕ} (ht : t ∈ S') :
    floydTransition j (floydInverseSet j S' t) t = S' := by
  rw [floydInverseSet_def, floydTransition_def]
  split_ifs with hj h1 h2
  · exact Finset.insert_erase hj
  · have htj : t = j := Classical.byContradiction fun hne ↦
      h1 (Finset.mem_erase.mpr ⟨hne, ht⟩)
    rw [htj]
    exact Finset.insert_erase hj
  · exfalso
    exact (Finset.mem_erase.mp h2).1 rfl
  · exact Finset.insert_erase ht

/-- The round-local Floyd rank bijection
$\Phi_{j,r} : \binom{[j]}{r - 1} \times [j + 1] \xrightarrow{\sim} \binom{[j + 1]}{r} \times [r]$
sending $(S, t) \mapsto (F(S, t), \mathrm{rank}_{F(S, t)}(t))$. -/
def floydRankEquiv (j r : ℕ) (hr : 1 ≤ r) :
    kSubsets j (r - 1) × Fin (j + 1) ≃ kSubsets (j + 1) r × Fin r where
  toFun p :=
    ⟨⟨floydTransition j p.1.1 p.2.1, floydTransition_mem_kSubsets hr p.1.2 p.2.2⟩,
      ⟨setRank (floydTransition j p.1.1 p.2.1) p.2.1,
        setRank_floydTransition_lt hr p.1.2 p.2.2⟩⟩
  invFun q :=
    let hcard : q.1.1.card = r := (mem_kSubsets.mp q.1.2).2
    let t := unrankSet q.1.1 (q.2.cast hcard.symm)
    let ht_mem : t ∈ q.1.1 := unrankSet_mem q.1.1 (q.2.cast hcard.symm)
    let ht_lt : t < j + 1 := Finset.mem_range.mp ((mem_kSubsets.mp q.1.2).1 ht_mem)
    ⟨⟨floydInverseSet j q.1.1 t, floydInverseSet_mem_kSubsets q.1.2 ht_mem⟩, ⟨t, ht_lt⟩⟩
  left_inv p := by
    rcases p with ⟨⟨S, hS⟩, ⟨t, ht⟩⟩
    have hS_lt : ∀ x ∈ S, x < j := fun x hx ↦
      Finset.mem_range.mp ((mem_kSubsets.mp hS).1 hx)
    have hcard : (floydTransition j S t).card = r := card_floydTransition hr hS ht
    have hcast :
        (Fin.cast hcard.symm
          ⟨setRank (floydTransition j S t) t, setRank_floydTransition_lt hr hS ht⟩) =
        ⟨setRank (floydTransition j S t) t,
          setRank_lt_card (mem_floydTransition_self j S t)⟩ := rfl
    have ht_unrank :
        unrankSet (floydTransition j S t)
          (Fin.cast hcard.symm
            ⟨setRank (floydTransition j S t) t, setRank_floydTransition_lt hr hS ht⟩) = t := by
      rw [hcast]
      exact unrankSet_setRank (mem_floydTransition_self j S t)
    refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
    · dsimp only
      rw [ht_unrank, floydInverseSet_floydTransition hS_lt t]
    · dsimp only
      exact ht_unrank
  right_inv q := by
    rcases q with ⟨⟨S', hS'⟩, d⟩
    have hcard : S'.card = r := (mem_kSubsets.mp hS').2
    let t := unrankSet S' (d.cast hcard.symm)
    have ht_mem : t ∈ S' := unrankSet_mem S' (d.cast hcard.symm)
    have htrans : floydTransition j (floydInverseSet j S' t) t = S' :=
      floydTransition_floydInverseSet ht_mem
    refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
    · dsimp only
      exact htrans
    · dsimp only
      rw [htrans]
      exact setRank_unrankSet S' (d.cast hcard.symm)

@[simp, grind =]
theorem floydRankEquiv_apply_fst (j r : ℕ) (hr : 1 ≤ r)
    (p : kSubsets j (r - 1) × Fin (j + 1)) :
    ((floydRankEquiv j r hr p).1 : Finset ℕ) = floydTransition j p.1.1 p.2.1 := by
  rfl

@[simp, grind =]
theorem floydRankEquiv_apply_snd (j r : ℕ) (hr : 1 ≤ r)
    (p : kSubsets j (r - 1) × Fin (j + 1)) :
    ((floydRankEquiv j r hr p).2 : ℕ) = setRank (floydTransition j p.1.1 p.2.1) p.2.1 := by
  rfl

@[simp, grind =]
theorem floydRankEquiv_symm_apply_fst (j r : ℕ) (hr : 1 ≤ r)
    (q : kSubsets (j + 1) r × Fin r) :
    (((floydRankEquiv j r hr).symm q).1 : Finset ℕ) =
      floydInverseSet j q.1.1 (unrankSet q.1.1 (q.2.cast (mem_kSubsets.mp q.1.2).2.symm)) := by
  rfl

@[simp, grind =]
theorem floydRankEquiv_symm_apply_snd (j r : ℕ) (hr : 1 ≤ r)
    (q : kSubsets (j + 1) r × Fin r) :
    (((floydRankEquiv j r hr).symm q).2 : ℕ) =
      unrankSet q.1.1 (q.2.cast (mem_kSubsets.mp q.1.2).2.symm) := by
  rfl

/-! ### 5. Associated cardinality identity -/

/-- The round-local counting identity $\binom{j}{r - 1}(j + 1) = \binom{j + 1}{r} r$ for $1 \le r$,
associated with the Floyd rank bijection $\Phi_{j,r}$. -/
theorem choose_pred_mul_succ_eq (j r : ℕ) (hr : 1 ≤ r) :
    j.choose (r - 1) * (j + 1) = (j + 1).choose r * r := by
  have hcard := Fintype.card_congr (floydRankEquiv j r hr)
  simpa only [Fintype.card_prod, fintype_card_kSubsets, Fintype.card_fin] using hcard

end Papers.arxiv_2607_14302
end
