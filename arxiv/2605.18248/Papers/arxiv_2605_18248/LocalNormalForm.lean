module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.Types
import Mathlib.Tactic.Linarith

/-!
# Local Normal Form on Labelled Chains

This module formalizes Lemma 2.4 (`lem:local`) and the ordered type-sequence representation
(`eq-vp`) of Alexander Rabinovich, "Decidability of MSO Reparameterization over Countable Chains"
(`arXiv:2605.18248`).

## Main definitions

- `Papers.arxiv_2605_18248.strictOrderFormula`: formula asserting `x_0 < x_1 < ... < x_{m-1}`.
- `Papers.arxiv_2605_18248.intervalSubchain`: the `m + 1` induced subchains
  `(-∞, x_0), [x_0, x_1), ..., [x_{m-1}, ∞)` (or `M` when `m = 0`).
- `Papers.arxiv_2605_18248.orderedTypeFormula`: formula `eq-vp` asserting strict order and
  prescribed `r`-types on all `m + 1` intervals.
- `Papers.arxiv_2605_18248.MSOType.hasMin`, `MSOType.minPointType`: computable extraction of
  minimum-element existence and marked minimum-element `q`-type from an `r`-type (`r ≥ q + 2`).
- `Papers.arxiv_2605_18248.localNormalFormTuples`, `localNormalForm`: computable finite
  positive Boolean combination (disjunction of `orderedTypeFormula` disjuncts) equivalent to
  `φ(x̄) ∧ ⋀_{i < m - 1} x_i < x_{i+1}`.

## Main results

- `Papers.arxiv_2605_18248.realize_orderedTypeFormula`: semantics of `eq-vp`.
- `Papers.arxiv_2605_18248.realize_localNormalForm`: Lemma 2.4 (`lem:local`).

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

universe u

/-! ### Strict Order and Interval Subchains -/

/-- Formula asserting `x_0 < x_1 < ... < x_{m-1}` on `m` first-order variables. -/
def strictOrderFormula {k m : ℕ} : ChainMSOFormula k m 0 :=
  ChainMSOFormula.bigAnd ((List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (i < ·)).map fun j => ChainMSOFormula.lt i j)

theorem realize_strictOrderFormula {k m : ℕ} {M : Chain.{u} k} (v : Fin m → M.carrier) :
    (strictOrderFormula : ChainMSOFormula k m 0).Realize M v Fin.elim0 ↔ StrictMono v := by
  simp only [strictOrderFormula, ChainMSOFormula.realize_bigAnd, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and]
  constructor
  · intro h i j hij
    exact h _ ⟨i, j, decide_eq_true hij, rfl⟩
  · intro h φ hφ
    rcases hφ with ⟨i, j, hij, rfl⟩
    exact h (of_decide_eq_true hij)

/-- The `idx`-th interval subset of `M` determined by `v : Fin m → M.carrier`:
for `m = 0`, `Set.univ`; for `m ≥ 1`, `(-∞, v 0)`, `[v i, v (i+1))`, and `[v (m-1), ∞)`. -/
@[expose]
def intervalSet {k m : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier) (idx : Fin (m + 1)) :
    Set M.carrier :=
  match m, v, idx with
  | 0, _, _ => Set.univ
  | m' + 1, v, idx =>
      if h0 : idx.1 = 0 then
        { z | z < v 0 }
      else if hlast : idx.1 = m' + 1 then
        { z | v (Fin.last m') ≤ z }
      else
        { z | v ⟨idx.1 - 1, by omega⟩ ≤ z ∧ z < v ⟨idx.1, by omega⟩ }

theorem mem_intervalSet_zero {k m : ℕ} {M : Chain.{u} k} {v : Fin (m + 1) → M.carrier}
    {z : M.carrier} :
    z ∈ intervalSet M v 0 ↔ z < v 0 := by
  simp [intervalSet]

theorem mem_intervalSet_last {k m : ℕ} {M : Chain.{u} k} {v : Fin (m + 1) → M.carrier}
    {z : M.carrier} :
    z ∈ intervalSet M v (Fin.last (m + 1)) ↔ v (Fin.last m) ≤ z := by
  simp [intervalSet]

theorem mem_intervalSet_mid {k m : ℕ} {M : Chain.{u} k} {v : Fin (m + 1) → M.carrier}
    {idx : Fin (m + 2)} (h0 : idx.1 ≠ 0) (hlast : idx.1 ≠ m + 1) {z : M.carrier} :
    z ∈ intervalSet M v idx ↔
      v ⟨idx.1 - 1, by omega⟩ ≤ z ∧ z < v ⟨idx.1, by omega⟩ := by
  simp [intervalSet, h0, hlast]

theorem mem_intervalSet_succ_castSucc {k m : ℕ} {M : Chain.{u} k} {v : Fin (m + 1) → M.carrier}
    {i : Fin m} {z : M.carrier} :
    z ∈ intervalSet M v i.succ.castSucc ↔ v i.castSucc ≤ z ∧ z < v i.succ := by
  have h0 : i.succ.castSucc.1 ≠ 0 := by simp
  have hlast : i.succ.castSucc.1 ≠ m + 1 := by simp; omega
  rw [mem_intervalSet_mid h0 hlast]
  rfl

/-- The induced subchain on `intervalSet M v idx`. -/
@[expose]
def intervalSubchain {k m : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier) (idx : Fin (m + 1)) :
    Chain.{u} k :=
  M.restrict (intervalSet M v idx)

/-- Quantifier-free MSO guard formula defining `intervalSet M v idx`. -/
def intervalGuard {k m : ℕ} (idx : Fin (m + 1)) : ChainMSOFormula k (m + 1) 0 :=
  match m, idx with
  | 0, _ => ChainMSOFormula.top
  | m' + 1, idx =>
      if h0 : idx.1 = 0 then
        ChainMSOFormula.lt (Fin.last (m' + 1)) (0 : Fin (m' + 1)).castSucc
      else if hlast : idx.1 = m' + 1 then
        ChainMSOFormula.le (Fin.last m').castSucc (Fin.last (m' + 1))
      else
        ChainMSOFormula.and
          (ChainMSOFormula.le (⟨idx.1 - 1, by omega⟩ : Fin (m' + 1)).castSucc (Fin.last (m' + 1)))
          (ChainMSOFormula.lt (Fin.last (m' + 1)) (⟨idx.1, by omega⟩ : Fin (m' + 1)).castSucc)

theorem realize_intervalGuard {k m : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier)
    (idx : Fin (m + 1)) (z : M.carrier) :
    (intervalGuard idx).Realize M (Fin.snoc v z) Fin.elim0 ↔ z ∈ intervalSet M v idx := by
  cases m with
  | zero =>
    simp [intervalGuard, intervalSet]
  | succ m' =>
    dsimp only [intervalGuard, intervalSet]
    split_ifs with h0 hlast
    · simp only [ChainMSOFormula.realize_lt, Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    · simp only [ChainMSOFormula.realize_le, Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    · simp only [ChainMSOFormula.realize_and, ChainMSOFormula.realize_le,
        ChainMSOFormula.realize_lt, Fin.snoc_last, Fin.snoc_castSucc]
      rfl

/-- MSO formula asserting that `intervalSubchain M v idx` has `r`-type `τ`. -/
def intervalTypeEqFormula {k r m : ℕ} (idx : Fin (m + 1)) (τ : MSOType k r 0 0) :
    ChainMSOFormula k m 0 :=
  ChainMSOFormula.relativizeSentence (intervalGuard idx) τ.hintikkaFormula

theorem realize_intervalTypeEqFormula {k r m : ℕ} {M : Chain.{u} k} (v : Fin m → M.carrier)
    (idx : Fin (m + 1)) (τ : MSOType k r 0 0) :
    (intervalTypeEqFormula idx τ).Realize M v Fin.elim0 ↔
      chainSentType r (intervalSubchain M v idx) = τ := by
  rw [intervalTypeEqFormula, ChainMSOFormula.realize_relativizeSentence, realize_hintikkaFormula]
  have hset : { z | (intervalGuard idx).Realize M (Fin.snoc v z) Fin.elim0 } =
      intervalSet M v idx := by
    ext z
    exact realize_intervalGuard M v idx z
  rw [hset]
  rfl

/-- Equation (`eq-vp`, `main.tex:812-823`): formula asserting `x_0 < ... < x_{m-1}` and that
each interval `(-∞, x_0), [x_0, x_1), ..., [x_{m-1}, ∞)` has `r`-type `τ idx`. -/
def orderedTypeFormula {k r m : ℕ} (τ : Fin (m + 1) → MSOType k r 0 0) : ChainMSOFormula k m 0 :=
  ChainMSOFormula.and strictOrderFormula
    (ChainMSOFormula.bigAnd ((List.finRange (m + 1)).map fun idx =>
      intervalTypeEqFormula idx (τ idx)))

theorem realize_orderedTypeFormula {k r m : ℕ} {M : Chain.{u} k}
    (τ : Fin (m + 1) → MSOType k r 0 0) (v : Fin m → M.carrier) :
    (orderedTypeFormula τ).Realize M v Fin.elim0 ↔
      StrictMono v ∧ ∀ idx : Fin (m + 1), chainSentType r (intervalSubchain M v idx) = τ idx := by
  simp only [orderedTypeFormula, ChainMSOFormula.realize_and, realize_strictOrderFormula,
    ChainMSOFormula.realize_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, realize_intervalTypeEqFormula]

/-! ### Minimum Element Detection and Extraction -/

/-- Formula with one free variable asserting `∀ y, ¬ (y < x_0)` ("`x_0` is the minimum element"). -/
def isMinFormula {k : ℕ} : ChainMSOFormula k 1 0 :=
  (ChainMSOFormula.lt (Fin.last 1) (0 : Fin 1).castSucc).not.all

theorem qr_isMinFormula {k : ℕ} : (isMinFormula (k := k)).qr = 1 := by
  simp [isMinFormula]

theorem realize_isMinFormula {k : ℕ} {M : Chain.{u} k} (a : M.carrier) :
    (isMinFormula (k := k)).Realize M (Fin.snoc Fin.elim0 a) Fin.elim0 ↔
      ∀ b : M.carrier, ¬ b < a := by
  simp only [isMinFormula, ChainMSOFormula.realize_all, ChainMSOFormula.realize_not,
    ChainMSOFormula.realize_lt, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

/-- Sentence asserting that the chain has a minimum element (`qr = 2`). -/
def hasMinSentence {k : ℕ} : ChainMSOSentence k :=
  isMinFormula.ex

theorem qr_hasMinSentence {k : ℕ} : (hasMinSentence (k := k)).qr = 2 := by
  simp [hasMinSentence, qr_isMinFormula]

theorem realize_hasMinSentence {k : ℕ} {M : Chain.{u} k} :
    (hasMinSentence (k := k)).Realize M Fin.elim0 Fin.elim0 ↔
      ∃ a : M.carrier, ∀ b : M.carrier, ¬ b < a := by
  simp [hasMinSentence, realize_isMinFormula]

/-- Sentence asserting that the chain is nonempty (`qr = 1`). -/
def isNonemptySentence {k : ℕ} : ChainMSOSentence k :=
  ChainMSOFormula.top.ex

theorem qr_isNonemptySentence {k : ℕ} : (isNonemptySentence (k := k)).qr = 1 := by
  simp [isNonemptySentence]

theorem realize_isNonemptySentence {k : ℕ} {M : Chain.{u} k} :
    (isNonemptySentence (k := k)).Realize M Fin.elim0 Fin.elim0 ↔ Nonempty M.carrier := by
  simp only [isNonemptySentence, ChainMSOFormula.realize_ex, ChainMSOFormula.realize_top]
  exact ⟨fun ⟨a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨a, trivial⟩⟩

namespace MSOType

/-- Computable test for whether a rank-`r` (`r ≥ 1`) sentence type asserts nonemptiness. -/
def isNonempty {k r : ℕ} (hr : 1 ≤ r) (t : MSOType k r 0 0) : Bool :=
  evalFormula isNonemptySentence (by rw [qr_isNonemptySentence]; exact hr) t

theorem isNonempty_chainSentType {k r : ℕ} (hr : 1 ≤ r) (M : Chain.{u} k) :
    (chainSentType r M).isNonempty hr = true ↔ Nonempty M.carrier := by
  exact (realize_iff_evalFormula isNonemptySentence _ M Fin.elim0 Fin.elim0).symm.trans
    realize_isNonemptySentence

/-- Computable test for whether a rank-`r` (`r ≥ 2`) sentence type asserts existence of a minimum
element. -/
def hasMin {k r : ℕ} (hr : 2 ≤ r) (t : MSOType k r 0 0) : Bool :=
  evalFormula hasMinSentence (by rw [qr_hasMinSentence]; exact hr) t

theorem hasMin_chainSentType {k r : ℕ} (hr : 2 ≤ r) (M : Chain.{u} k) :
    (chainSentType r M).hasMin hr = true ↔ ∃ a : M.carrier, ∀ b : M.carrier, ¬ b < a := by
  exact (realize_iff_evalFormula hasMinSentence _ M Fin.elim0 Fin.elim0).symm.trans
    realize_hasMinSentence

/-- Computably extract the `q`-type of `(M, min M)` from the `r`-type of `M` when `q + 2 ≤ r`. -/
def minPointType {k q : ℕ} :
    {r : ℕ} → q + 2 ≤ r → MSOType k r 0 0 → Option (MSOType k q 1 0)
  | 0, hr, _ => absurd hr (by omega)
  | r' + 1, hr, t =>
      match ((allList k r' 1 0).filter fun s =>
          s ∈ t.2.1 && evalFormula isMinFormula (by rw [qr_isMinFormula]; omega) s) with
      | [] => none
      | s :: _ => some (s.projLe (by omega))

theorem minPointType_chainSentType {k q r : ℕ} (hr : q + 2 ≤ r) (M : Chain.{u} k)
    (a : M.carrier) (ha : ∀ b : M.carrier, ¬ b < a) :
    minPointType hr (chainSentType r M) =
      some (chainType q M (Fin.snoc Fin.elim0 a) Fin.elim0) := by
  cases r with
  | zero => omega
  | succ r' =>
    have hr1 : 1 ≤ r' := by omega
    have hq : q ≤ r' := by omega
    let pred : MSOType k r' 1 0 → Bool := fun s =>
      s ∈ (chainSentType (r' + 1) M).2.1 &&
        evalFormula isMinFormula (by rw [qr_isMinFormula]; exact hr1) s
    have hmem : chainType r' M (Fin.snoc Fin.elim0 a) Fin.elim0 ∈
        (allList k r' 1 0).filter pred := by
      rw [List.mem_filter]
      refine ⟨mem_allList k _, ?_⟩
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨(mem_chainType_foSet M Fin.elim0 Fin.elim0 _).mpr ⟨a, rfl⟩, ?_⟩
      rw [← realize_iff_evalFormula]
      exact (realize_isMinFormula a).mpr ha
    have huniq : ∀ s ∈ (allList k r' 1 0).filter pred,
        s = chainType r' M (Fin.snoc Fin.elim0 a) Fin.elim0 := by
      intro s hs
      rw [List.mem_filter] at hs
      rcases Bool.and_eq_true_iff.mp hs.2 with ⟨hfo, hmin⟩
      obtain ⟨b, rfl⟩ := (mem_chainType_foSet M Fin.elim0 Fin.elim0 s).mp (of_decide_eq_true hfo)
      have hb : ∀ c : M.carrier, ¬ c < b :=
        (realize_isMinFormula b).mp ((realize_iff_evalFormula _ _ M _ _).mpr hmin)
      have hab : b = a := le_antisymm (not_lt.mp (hb a)) (not_lt.mp (ha b))
      subst hab
      rfl
    dsimp only [minPointType]
    generalize hL : (allList k r' 1 0).filter pred = L at hmem huniq
    cases L with
    | nil => cases hmem
    | cons s rest =>
      have hs : s = chainType r' M (Fin.snoc Fin.elim0 a) Fin.elim0 :=
        huniq s List.mem_cons_self
      subst hs
      simp only [Option.some.injEq]
      exact chainType_projLe M (Fin.snoc Fin.elim0 a) Fin.elim0 hq

end MSOType

/-! ### Combining Interval Types and Local Normal Form (Lemma 2.4 / `lem:local`) -/

/-- Computably combine the `r`-types of `(-∞, x_0), [x_0, x_1), ..., [x_{m-1}, ∞)` into the
`q`-type of `(M, x_0, ..., x_{m-1})` when `q + 2 ≤ r`. -/
def combineIntervalTypes {k q r : ℕ} (hr : q + 2 ≤ r) :
    {m : ℕ} → (Fin (m + 1) → MSOType k r 0 0) → Option (MSOType k q m 0)
  | 0, τ => some ((τ 0).projLe (by omega))
  | m + 1, τ =>
      (combineIntervalTypes hr (fun i : Fin (m + 1) => τ i.castSucc)).bind fun acc =>
        (MSOType.minPointType hr (τ (Fin.last (m + 1)))).map fun lastT =>
          addType acc lastT

/-- Helper: splitting `M` into `{z | z < b}` and `{z | b ≤ z}`. -/
private noncomputable def splitAtEquiv {k : ℕ} (M : Chain.{u} k) (b : M.carrier) :
    ChainEquiv ((M.restrict { z | z < b }).sum (M.restrict { z | b ≤ z })) M := by
  classical
  exact
    { toOrderIso :=
        { toFun := fun x => Sum.elim Subtype.val Subtype.val (ofLex x)
          invFun := fun a =>
            if ha : a < b then Sum.inlₗ ⟨a, ha⟩ else Sum.inrₗ ⟨a, not_lt.mp ha⟩
          left_inv := fun x => by
            cases x with
            | inl a => exact dite_eq_left_of_eq_true (eq_true a.2)
            | inr c => exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr c.2))
          right_inv := fun a => by
            by_cases ha : a < b
            · simp [ha, Sum.inlₗ]; rfl
            · simp [ha, Sum.inrₗ]; rfl
          map_rel_iff' := by
            intro x y
            cases x with
            | inl a =>
              cases y with
              | inl a' =>
                change a ≤ a' ↔ toLex (Sum.inl a) ≤ toLex (Sum.inl a')
                exact Sum.Lex.inl_le_inl_iff.symm
              | inr c' =>
                change a.1 ≤ c'.1 ↔ toLex (Sum.inl a) ≤ toLex (Sum.inr c')
                rw [iff_true_intro (Sum.Lex.inl_le_inr a c'), iff_true]
                exact le_of_lt (lt_of_lt_of_le a.2 c'.2)
            | inr c =>
              cases y with
              | inl a' =>
                change c.1 ≤ a'.1 ↔ toLex (Sum.inr c) ≤ toLex (Sum.inl a')
                rw [iff_false_intro Sum.Lex.not_inr_le_inl, iff_false]
                exact not_le.mpr (lt_of_lt_of_le a'.2 c.2)
              | inr c' =>
                change c ≤ c' ↔ toLex (Sum.inr c) ≤ toLex (Sum.inr c')
                exact Sum.Lex.inr_le_inr_iff.symm }
      map_pred := fun p x => by
        cases x with
        | inl a => rfl
        | inr c => rfl }

private theorem splitAtEquiv_inl {k : ℕ} (M : Chain.{u} k) (b : M.carrier)
    (a : (M.restrict { z | z < b }).carrier) :
    (splitAtEquiv M b).toOrderIso (Sum.inlₗ a) = a.1 := by
  classical
  rfl

private theorem splitAtEquiv_inr {k : ℕ} (M : Chain.{u} k) (b : M.carrier)
    (c : (M.restrict { z | b ≤ z }).carrier) :
    (splitAtEquiv M b).toOrderIso (Sum.inrₗ c) = c.1 := by
  classical
  rfl

private theorem chainType_restrict_univ {k q : ℕ} (M : Chain.{u} k) :
    chainSentType q (M.restrict Set.univ) = chainSentType q M := by
  let e : ChainEquiv (M.restrict Set.univ) M :=
    { toOrderIso :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      map_pred := fun _ _ => Iff.rfl }
  exact (chainSentType_congr e q).symm

/-- Prefix interval equivalence: restricting `{z | z < v (last m)}` to the first `m + 1`
intervals of `Fin.init v` is isomorphic to `intervalSubchain M v idx.castSucc`. -/
private def initIntervalEquiv {k m : ℕ} (M : Chain.{u} k) (v : Fin (m + 1) → M.carrier)
    (hv : StrictMono v) (idx : Fin (m + 1)) :
    ChainEquiv
      (intervalSubchain (M.restrict { z | z < v (Fin.last m) })
        (fun i : Fin m => ⟨v i.castSucc, hv (Fin.castSucc_lt_last i)⟩) idx)
      (intervalSubchain M v idx.castSucc) where
  toOrderIso :=
    { toFun := fun ⟨⟨z, hlt⟩, hmem⟩ => ⟨z, by
        cases m with
        | zero =>
          have h0 : idx.castSucc.1 = 0 := by
            have := idx.2
            simp only [Fin.val_castSucc]
            omega
          dsimp only [intervalSet]
          rw [dite_eq_left_of_eq_true (eq_true h0)]
          exact hlt
        | succ m' =>
          have hidx : idx.1 < m' + 2 := idx.2
          by_cases h0 : idx.1 = 0
          · have h0' : idx.castSucc.1 = 0 := h0
            dsimp only [intervalSet] at hmem ⊢
            rw [dite_eq_left_of_eq_true (eq_true h0)] at hmem
            rw [dite_eq_left_of_eq_true (eq_true h0')]
            exact hmem
          · have h0' : idx.castSucc.1 ≠ 0 := h0
            have hlast' : idx.castSucc.1 ≠ m' + 2 := by
              simp only [Fin.val_castSucc]
              omega
            dsimp only [intervalSet] at hmem ⊢
            rw [dite_eq_right_of_eq_false (eq_false h0'),
              dite_eq_right_of_eq_false (eq_false hlast')]
            by_cases hlast : idx.1 = m' + 1
            · rw [dite_eq_right_of_eq_false (eq_false h0),
                dite_eq_left_of_eq_true (eq_true hlast)] at hmem
              refine ⟨?_, ?_⟩
              · have h1 : (⟨idx.castSucc.1 - 1, by omega⟩ : Fin (m' + 2)) =
                    (Fin.last m').castSucc := by
                  ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
                rw [h1]
                exact hmem
              · have h2 : (⟨idx.castSucc.1, by omega⟩ : Fin (m' + 2)) = Fin.last (m' + 1) := by
                  ext; exact hlast
                rw [h2]
                exact hlt
            · rw [dite_eq_right_of_eq_false (eq_false h0),
                dite_eq_right_of_eq_false (eq_false hlast)] at hmem
              exact hmem⟩
      invFun := fun ⟨z, hmem⟩ =>
        ⟨⟨z, by
          cases m with
          | zero =>
            have h0 : idx.castSucc.1 = 0 := by
              have := idx.2
              simp only [Fin.val_castSucc]
              omega
            dsimp only [intervalSet] at hmem
            rw [dite_eq_left_of_eq_true (eq_true h0)] at hmem
            exact hmem
          | succ m' =>
            have hidx : idx.1 < m' + 2 := idx.2
            by_cases h0 : idx.1 = 0
            · have h0' : idx.castSucc.1 = 0 := h0
              dsimp only [intervalSet] at hmem
              rw [dite_eq_left_of_eq_true (eq_true h0')] at hmem
              exact lt_trans hmem (hv (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ m')))
            · have h0' : idx.castSucc.1 ≠ 0 := h0
              have hlast' : idx.castSucc.1 ≠ m' + 2 := by
                simp only [Fin.val_castSucc]
                omega
              dsimp only [intervalSet] at hmem
              rw [dite_eq_right_of_eq_false (eq_false h0'),
                dite_eq_right_of_eq_false (eq_false hlast')] at hmem
              exact lt_of_lt_of_le hmem.2 (hv.monotone (Fin.le_last _))⟩, by
          cases m with
          | zero => trivial
          | succ m' =>
            have hidx : idx.1 < m' + 2 := idx.2
            by_cases h0 : idx.1 = 0
            · have h0' : idx.castSucc.1 = 0 := h0
              dsimp only [intervalSet] at hmem ⊢
              rw [dite_eq_left_of_eq_true (eq_true h0')] at hmem
              rw [dite_eq_left_of_eq_true (eq_true h0)]
              exact hmem
            · have h0' : idx.castSucc.1 ≠ 0 := h0
              have hlast' : idx.castSucc.1 ≠ m' + 2 := by
                simp only [Fin.val_castSucc]
                omega
              dsimp only [intervalSet] at hmem ⊢
              rw [dite_eq_right_of_eq_false (eq_false h0'),
                dite_eq_right_of_eq_false (eq_false hlast')] at hmem
              by_cases hlast : idx.1 = m' + 1
              · rw [dite_eq_right_of_eq_false (eq_false h0),
                  dite_eq_left_of_eq_true (eq_true hlast)]
                have h1 : (⟨idx.castSucc.1 - 1, by omega⟩ : Fin (m' + 2)) =
                    (Fin.last m').castSucc := by
                  ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
                rw [h1] at hmem
                exact hmem.1
              · rw [dite_eq_right_of_eq_false (eq_false h0),
                  dite_eq_right_of_eq_false (eq_false hlast)]
                exact hmem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  map_pred _ _ := Iff.rfl

/-- Combining the `r`-types of all `m + 1` intervals of a strictly increasing `m`-tuple `v`
recovers `chainType q M v Fin.elim0` whenever `q + 2 ≤ r`. -/
theorem combineIntervalTypes_chainSentType {k q r : ℕ} (hr : q + 2 ≤ r) :
    ∀ {m : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier),
      StrictMono v →
      combineIntervalTypes hr (fun idx => chainSentType r (intervalSubchain M v idx)) =
        some (chainType q M v Fin.elim0)
  | 0, M, v, _ => by
      simp only [combineIntervalTypes, Option.some.injEq]
      have h0 : intervalSubchain M v 0 = M.restrict Set.univ := rfl
      rw [h0, chainType_restrict_univ]
      change (chainType r M Fin.elim0 Fin.elim0).projLe _ = chainType q M v Fin.elim0
      rw [chainType_projLe]
      congr 1
      funext i; exact i.elim0
  | m + 1, M, v, hv => by
      let b : M.carrier := v (Fin.last m)
      let ML : Chain.{u} k := M.restrict { z | z < b }
      let MR : Chain.{u} k := M.restrict { z | b ≤ z }
      let vL : Fin m → ML.carrier := fun i => ⟨v i.castSucc, hv (Fin.castSucc_lt_last i)⟩
      have hvL : StrictMono vL := fun i j hij => hv (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hIH := combineIntervalTypes_chainSentType hr ML vL hvL
      have hInt : (fun idx : Fin (m + 1) =>
          chainSentType r (intervalSubchain M v idx.castSucc)) =
          (fun idx : Fin (m + 1) => chainSentType r (intervalSubchain ML vL idx)) := by
        funext idx
        exact chainSentType_congr (initIntervalEquiv M v hv idx) r
      have hLastSub : intervalSubchain M v (Fin.last (m + 1)) = MR := by
        simp [intervalSubchain, intervalSet, MR, b]
      have hMin : MSOType.minPointType hr (chainSentType r MR) =
          some (chainType q MR (Fin.snoc Fin.elim0 ⟨b, le_refl b⟩) Fin.elim0) :=
        MSOType.minPointType_chainSentType hr MR ⟨b, le_refl b⟩ (fun c => not_lt.mpr c.2)
      simp only [combineIntervalTypes, hInt, hIH, hLastSub, hMin, Option.bind_some,
        Option.map_some, Option.some.injEq]
      let e := splitAtEquiv M b
      have hSum := chainType_sum q ML MR vL (Fin.snoc Fin.elim0 ⟨b, le_refl b⟩)
        (Fin.elim0 : Fin 0 → Set ML.carrier) (Fin.elim0 : Fin 0 → Set MR.carrier)
      rw [← hSum, ← chainType_congr e q]
      congr 1
      · funext i
        refine Fin.lastCases ?_ ?_ i
        · have hl : (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := by ext; simp
          rw [Function.comp_apply, hl, Fin.append_right]
          exact (splitAtEquiv_inr M b ⟨b, le_refl b⟩).trans (congrArg v hl)
        · intro j
          have hc : j.castSucc = Fin.castAdd 1 j := rfl
          rw [Function.comp_apply, hc, Fin.append_left]
          exact splitAtEquiv_inl M b (vL j)
      · funext j; exact j.elim0

/-! ### Computable Local Normal Form (Lemma 2.4 / `lem:local`) -/

/-- Computable list of all functions `Fin m → α` given a complete list of `α`. -/
private def finTupleList {α : Type*} (elems : List α) : (m : ℕ) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m + 1 => (finTupleList elems m).flatMap fun f => elems.map fun a => Fin.snoc f a

private theorem mem_finTupleList {α : Type*} {elems : List α} (h : ∀ a, a ∈ elems) :
    ∀ {m : ℕ} (f : Fin m → α), f ∈ finTupleList elems m
  | 0, f => by
      simp only [finTupleList, List.mem_singleton]
      funext i; exact i.elim0
  | m + 1, f => by
      rw [finTupleList, List.mem_flatMap]
      refine ⟨Fin.init f, mem_finTupleList h (Fin.init f), ?_⟩
      rw [List.mem_map]
      exact ⟨f (Fin.last m), h _, Fin.snoc_init_self f⟩

/-- Computable list of `r`-type sequences `(τ_0, ..., τ_m)` whose ordered type formula implies
`φ(x_0, ..., x_{m-1})` (Lemma 2.4 / `lem:local`). -/
def localNormalFormTuples {k m : ℕ} (φ : ChainMSOFormula k m 0) (r : ℕ) (hr : φ.qr + 2 ≤ r) :
    List (Fin (m + 1) → MSOType k r 0 0) :=
  (finTupleList (MSOType.allList k r 0 0) (m + 1)).filter fun τ =>
    match combineIntervalTypes (q := φ.qr) hr τ with
    | none => false
    | some t => MSOType.evalFormula φ (le_refl _) t

/-- Computable local normal form formula for `φ(x_0, ..., x_{m-1}) ∧ x_0 < ... < x_{m-1}`
(Lemma 2.4 / `lem:local`). -/
def localNormalForm {k m : ℕ} (φ : ChainMSOFormula k m 0) (r : ℕ) (hr : φ.qr + 2 ≤ r) :
    ChainMSOFormula k m 0 :=
  ChainMSOFormula.bigOr ((localNormalFormTuples φ r hr).map orderedTypeFormula)

/-- Lemma 2.4 (`lem:local`): for every `r ≥ qr(φ) + 2`, the formula
`φ(x_1, ..., x_m) ∧ ⋀_{i < m} x_i < x_{i+1}` is equivalent to the computable finite disjunction
`localNormalForm φ r hr` of interval-type assertions. -/
theorem realize_localNormalForm {k m : ℕ} (φ : ChainMSOFormula k m 0) (r : ℕ)
    (hr : φ.qr + 2 ≤ r) (M : Chain.{u} k) (v : Fin m → M.carrier) :
    (φ.and strictOrderFormula).Realize M v Fin.elim0 ↔
      (localNormalForm φ r hr).Realize M v Fin.elim0 := by
  simp only [localNormalForm, ChainMSOFormula.realize_and, realize_strictOrderFormula,
    ChainMSOFormula.realize_bigOr, List.mem_map, localNormalFormTuples, List.mem_filter,
    mem_finTupleList (MSOType.mem_allList k), true_and, exists_exists_and_eq_and,
    realize_orderedTypeFormula]
  constructor
  · rintro ⟨hφ, hv⟩
    refine ⟨fun idx => chainSentType r (intervalSubchain M v idx), ?_, hv, fun _ => rfl⟩
    rw [combineIntervalTypes_chainSentType hr M v hv]
    exact (realize_iff_evalFormula φ (le_refl _) M v Fin.elim0).mp hφ
  · rintro ⟨τ, hτ, hv, hEq⟩
    refine ⟨?_, hv⟩
    have hτEq : τ = fun idx => chainSentType r (intervalSubchain M v idx) := by
      funext idx; exact (hEq idx).symm
    rw [hτEq, combineIntervalTypes_chainSentType hr M v hv] at hτ
    exact (realize_iff_evalFormula φ (le_refl _) M v Fin.elim0).mpr hτ

/-- Semantic characterization of `localNormalFormTuples`: `φ(v) ∧ StrictMono v` holds iff some
tuple `τ ∈ localNormalFormTuples φ r hr` has its `orderedTypeFormula τ` realized at `v`. -/
theorem realize_localNormalForm_iff_exists {k m : ℕ} (φ : ChainMSOFormula k m 0) (r : ℕ)
    (hr : φ.qr + 2 ≤ r) (M : Chain.{u} k) (v : Fin m → M.carrier) :
    (φ.Realize M v Fin.elim0 ∧ StrictMono v) ↔
      ∃ τ ∈ localNormalFormTuples φ r hr, (orderedTypeFormula τ).Realize M v Fin.elim0 := by
  rw [← realize_strictOrderFormula, ← ChainMSOFormula.realize_and,
    realize_localNormalForm φ r hr M v, localNormalForm, ChainMSOFormula.realize_bigOr]
  simp only [List.mem_map, exists_exists_and_eq_and]

end Papers.arxiv_2605_18248

end
