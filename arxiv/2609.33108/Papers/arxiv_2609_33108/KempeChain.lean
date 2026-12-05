module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Lu, Jingru Zhao, Li Zhang, "Vizing's
   theorem for signed multigraphs", arXiv:2609.33108, https://arxiv.org/abs/2609.33108. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33108.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Signed Kempe Chains and Swapping

This module formalizes Section 2.1 of You Lu, Jingru Zhao, and Li Zhang,
*Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`), covering the color-swap
involution `kempePerm` (`π_{a,b}`), Kempe alternating trails `IsKempeWalk` and maximal signed
Kempe chains `kempeChainEnd`/`kempeChainWalk` (`K_{a,b}^γ`), and the signed Kempe swap lemma.

## Main declarations

- `kempePerm`: the involution `π_{a,b}` on `ℤ` swapping `a ↔ b` and `-a ↔ -b`, satisfying
  `kempePerm_invol`, `kempePerm_neg`, and invariance lemmas.
- `firstColorOfWalk`, `lastColorOfWalk`, `nextColorOfWalk`, `IsKempeWalk`: alternating half-edge
  color predicates along multigraph walks, with concatenation, splitting, and agreement APIs.
- `exists_kempeChain`, `kempeChainEnd`, `kempeChainWalk`, `kempeChain_unique`: existence and
  uniqueness of maximal signed Kempe chains `K_{a,b}^γ(v_0, v_m)`.
- `swapOnWalk`, `IsSignedEdgeColoring.swap_of_isKempeTrail`, and present-color updates for the
  three cases `v ∉ {v_0, v_m}`, `v_0 ≠ v_m`, and `v_0 = v_m`.

## Source correspondence

- `20260927-ec-multigraphs.tex` (Section 2.1):
  Eq. `(1)`, Definition `\label{df:kempe}`, and Lemma `\label{le:swap}`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

/-! ### The signed Kempe color permutation `π_{a,b}` -/

/-- The signed Kempe permutation `π_{a,b}` on `ℤ`, interchanging `a ↔ b` and `-a ↔ -b`
(or simply `a ↔ -a` when `b = -a`) and fixing all other integers. -/
def kempePerm (a b z : ℤ) : ℤ :=
  if z = a then b
  else if z = b then a
  else if z = -a then -b
  else if z = -b then -a
  else z

/-- Definitional unfolding of `kempePerm`. -/
theorem kempePerm_def (a b z : ℤ) :
    kempePerm a b z =
      if z = a then b
      else if z = b then a
      else if z = -a then -b
      else if z = -b then -a
      else z :=
  (rfl)

/-- `kempePerm a b` maps `a` to `b`. -/
@[simp]
theorem kempePerm_apply_left (a b : ℤ) : kempePerm a b a = b := by
  rw [kempePerm_def]
  simp

/-- `kempePerm a b` maps `b` to `a`. -/
@[simp]
theorem kempePerm_apply_right (a b : ℤ) : kempePerm a b b = a := by
  rw [kempePerm_def]
  split_ifs <;> omega

/-- When `a ≠ 0`, `kempePerm a b` maps `-a` to `-b`. -/
@[simp]
theorem kempePerm_apply_neg_left {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    kempePerm a b (-a) = -b := by
  rw [kempePerm_def]
  split_ifs <;> omega

/-- When `b ≠ 0`, `kempePerm a b` maps `-b` to `-a`. -/
@[simp]
theorem kempePerm_apply_neg_right (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    kempePerm a b (-b) = -a := by
  rw [kempePerm_def]
  split_ifs <;> omega

/-- `kempePerm a b` fixes integers outside `{a, b, -a, -b}`. -/
theorem kempePerm_apply_of_notMem {a b z : ℤ}
    (ha : z ≠ a) (hb : z ≠ b) (hna : z ≠ -a) (hnb : z ≠ -b) :
    kempePerm a b z = z := by
  rw [kempePerm_def]
  split_ifs <;> simp_all

/-- Symmetry of `kempePerm` in `a` and `b`. -/
theorem kempePerm_comm (a b z : ℤ) : kempePerm a b z = kempePerm b a z := by
  rw [kempePerm_def, kempePerm_def]
  split_ifs <;> omega

/-- `kempePerm a b` is an involution whenever `a ≠ 0` and `b ≠ 0`. -/
@[simp]
theorem kempePerm_invol {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℤ) :
    kempePerm a b (kempePerm a b z) = z := by
  rw [kempePerm_def, kempePerm_def]
  split_ifs <;> omega

/-- `kempePerm a b` is an odd function whenever `a ≠ 0` and `b ≠ 0` (Eq. `(1)`). -/
@[simp]
theorem kempePerm_neg {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℤ) :
    kempePerm a b (-z) = -kempePerm a b z := by
  rw [kempePerm_def, kempePerm_def]
  split_ifs <;> omega

/-- `kempePerm a b` commutes with multiplying by `-(signToInt s)`. -/
theorem kempePerm_neg_signToInt_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (s : Graph.Sign) (z : ℤ) :
    kempePerm a b (-(signToInt s) * z) = -(signToInt s) * kempePerm a b z := by
  cases s <;> simp [ha, hb]

/-- Injective cancellation for `kempePerm a b` when `a ≠ 0` and `b ≠ 0`. -/
theorem kempePerm_injective {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (kempePerm a b) := by
  intro x y h
  have := congrArg (kempePerm a b) h
  simpa [ha, hb] using this

/-- `kempePerm a b` preserves `colorSet k` whenever `a, b ∈ colorSet k` are nonzero. -/
theorem kempePerm_mem_colorSet_iff {k : ℕ} {a b z : ℤ}
    (hak : a ∈ colorSet k) (hbk : b ∈ colorSet k) (ha : a ≠ 0) (hb : b ≠ 0) :
    kempePerm a b z ∈ colorSet k ↔ z ∈ colorSet k := by
  have hfwd : ∀ w, w ∈ colorSet k → kempePerm a b w ∈ colorSet k := by
    intro w hw
    rw [kempePerm_def]
    split_ifs <;> simp [hak, hbk, hw]
  exact ⟨fun hz ↦ kempePerm_invol ha hb z ▸ hfwd _ hz, hfwd z⟩

/-- Any `z ∈ {a, b, -a, -b}` is moved by `kempePerm a b` when `a ≠ b` and `a, b ≠ 0`. -/
theorem kempePerm_ne_self_of_mem {a b z : ℤ} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : z = a ∨ z = b ∨ z = -a ∨ z = -b) : kempePerm a b z ≠ z := by
  rw [kempePerm_def]
  rcases hz with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

/-- If `|z| = |a|` then `|kempePerm a b z| = |b|` (when `a ≠ 0`). -/
theorem abs_kempePerm_of_abs_eq_left {a b z : ℤ} (ha : a ≠ 0)
    (h : |z| = |a|) : |kempePerm a b z| = |b| := by
  rcases abs_eq_abs.mp h with rfl | rfl <;> simp [ha]

/-- If `|z| = |b|` then `|kempePerm a b z| = |a|` (when `b ≠ 0`). -/
theorem abs_kempePerm_of_abs_eq_right {a b z : ℤ} (hb : b ≠ 0)
    (h : |z| = |b|) : |kempePerm a b z| = |a| := by
  rcases abs_eq_abs.mp h with rfl | rfl <;> simp [hb]

/-- Every half-edge color in `{a, b, -a, -b}` stays in `{a, b, -a, -b}` under `kempePerm a b`. -/
theorem kempePerm_mem_four {a b z : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : z = a ∨ z = b ∨ z = -a ∨ z = -b) :
    kempePerm a b z = a ∨ kempePerm a b z = b ∨
      kempePerm a b z = -a ∨ kempePerm a b z = -b := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

/-- Negating both parameters leaves `kempePerm` unchanged when `a ≠ 0` and `b ≠ 0`. -/
@[simp]
theorem kempePerm_neg_neg {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℤ) :
    kempePerm (-a) (-b) z = kempePerm a b z := by
  rw [kempePerm_def, kempePerm_def]
  split_ifs <;> omega

/-- Multiplying both parameters by `-(signToInt s)` leaves `kempePerm` unchanged when `a ≠ 0`
and `b ≠ 0`. -/
theorem kempePerm_neg_signToInt_mul_both (s : Graph.Sign) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℤ) :
    kempePerm (-(signToInt s) * a) (-(signToInt s) * b) z = kempePerm a b z := by
  cases s <;> simp [ha, hb]

/-- Multiplying both parameters by `signToInt s` leaves `kempePerm` unchanged when `a ≠ 0`
and `b ≠ 0`. -/
@[simp]
theorem kempePerm_signToInt_mul_both (s : Graph.Sign) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℤ) :
    kempePerm (signToInt s * a) (signToInt s * b) z = kempePerm a b z := by
  cases s <;> simp [ha, hb]

/-- `kempePerm a' (-a')` equals `kempePerm a (-a)` whenever `|a'| = |a|`. -/
theorem kempePerm_neg_right_of_abs_eq {a a' : ℤ} (habs : |a'| = |a|) (z : ℤ) :
    kempePerm a' (-a') z = kempePerm a (-a) z := by
  rcases abs_eq_abs.mp habs with rfl | rfl
  · rfl
  · rw [kempePerm_def, kempePerm_def]; split_ifs <;> omega

/-! ### Alternating walks and Kempe trail structure -/

section KempeWalk

variable {α : Type u} {β : Type v} {H : Graph α β}

/-- The first half-edge color of a walk `p`, defaulting to `d₀` on the empty walk. -/
def firstColorOfWalk (γ : β → α → ℤ) (d₀ : ℤ) : ∀ {x y : α}, H.Walk x y → ℤ
  | _, _, .nil => d₀
  | x, _, .cons e _ _ => γ e x

/-- The last half-edge color of a walk `p`, defaulting to `d₀` on the empty walk. -/
def lastColorOfWalk (γ : β → α → ℤ) (d₀ : ℤ) : ∀ {x y : α}, H.Walk x y → ℤ
  | _, _, .nil => d₀
  | _, y, .cons e _ .nil => γ e y
  | _, _, .cons _ _ (.cons e' h' p) => lastColorOfWalk γ d₀ (.cons e' h' p)

/-- The required outgoing color after traversing a walk `p` starting with requirement `req`. -/
def nextColorOfWalk (H : Graph α β) (γ : β → α → ℤ) (a b : ℤ) (req : ℤ) :
    ∀ {x y : α}, H.Walk x y → ℤ
  | _, _, .nil => req
  | _, _, .cons (y := w) e _ p => nextColorOfWalk H γ a b (kempePerm a b (γ e w)) p

/-- A walk `p` satisfies the alternating Kempe-chain recurrence with initial requirement `req`. -/
def IsKempeWalk (H : Graph α β) (γ : β → α → ℤ) (a b : ℤ) :
    ∀ {x y : α}, H.Walk x y → ℤ → Prop
  | _, _, .nil, _ => True
  | x, _, .cons (y := w) e _ p, req =>
      γ e x = req ∧ IsKempeWalk H γ a b p (kempePerm a b (γ e w))

@[simp]
theorem firstColorOfWalk_nil (γ : β → α → ℤ) (d₀ : ℤ) (x : α) :
    firstColorOfWalk γ d₀ (.nil : H.Walk x x) = d₀ :=
  (rfl)

@[simp]
theorem firstColorOfWalk_cons (γ : β → α → ℤ) (d₀ : ℤ) {x y z : α}
    (e : β) (h : H.IsLink e x y) (p : H.Walk y z) :
    firstColorOfWalk γ d₀ (.cons e h p) = γ e x :=
  (rfl)

@[simp]
theorem lastColorOfWalk_nil (γ : β → α → ℤ) (d₀ : ℤ) (x : α) :
    lastColorOfWalk γ d₀ (.nil : H.Walk x x) = d₀ :=
  (rfl)

@[simp]
theorem lastColorOfWalk_singleton (γ : β → α → ℤ) (d₀ : ℤ) {x y : α}
    (e : β) (h : H.IsLink e x y) :
    lastColorOfWalk γ d₀ (.cons e h .nil) = γ e y :=
  (rfl)

@[simp]
theorem lastColorOfWalk_cons_cons (γ : β → α → ℤ) (d₀ : ℤ) {x y z w : α}
    (e : β) (h : H.IsLink e x y) (e' : β) (h' : H.IsLink e' y z) (p : H.Walk z w) :
    lastColorOfWalk γ d₀ (.cons e h (.cons e' h' p)) =
      lastColorOfWalk γ d₀ (.cons e' h' p) :=
  (rfl)

theorem lastColorOfWalk_cons_of_not_nil (γ : β → α → ℤ) (d₀ : ℤ) {x y z : α}
    (e : β) (h : H.IsLink e x y) {p : H.Walk y z} (hp : ¬ p.Nil) :
    lastColorOfWalk γ d₀ (.cons e h p) = lastColorOfWalk γ d₀ p := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons e' h' q => rfl

theorem lastColorOfWalk_indep (γ : β → α → ℤ) (d₁ d₂ : ℤ) {x y : α}
    {p : H.Walk x y} (hp : ¬ p.Nil) :
    lastColorOfWalk γ d₁ p = lastColorOfWalk γ d₂ p := by
  induction p with
  | nil => exact (hp .nil).elim
  | cons e h q ih =>
    cases q with
    | nil => rfl
    | cons e' h' q' =>
      rw [lastColorOfWalk_cons_cons, lastColorOfWalk_cons_cons]
      exact ih (by simp)

@[simp]
theorem nextColorOfWalk_nil (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ) (x : α) :
    nextColorOfWalk H γ a b req (.nil : H.Walk x x) = req :=
  (rfl)

@[simp]
theorem nextColorOfWalk_cons (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ)
    {x y z : α} (e : β) (h : H.IsLink e x y) (p : H.Walk y z) :
    nextColorOfWalk H γ a b req (.cons e h p) =
      nextColorOfWalk H γ a b (kempePerm a b (γ e y)) p :=
  (rfl)

theorem nextColorOfWalk_eq_kempePerm_last (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ)
    {x y : α} {p : H.Walk x y} (hp : ¬ p.Nil) :
    nextColorOfWalk H γ a b req p = kempePerm a b (lastColorOfWalk γ 0 p) := by
  induction p generalizing req with
  | nil => exact (hp .nil).elim
  | cons e h q ih =>
    cases q with
    | nil => simp
    | cons e' h' q' =>
      rw [nextColorOfWalk_cons, lastColorOfWalk_cons_cons]
      exact ih _ (by simp)

@[simp]
theorem isKempeWalk_nil (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ) (x : α) :
    IsKempeWalk H γ a b (.nil : H.Walk x x) req :=
  trivial

@[simp]
theorem isKempeWalk_cons (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ)
    {x y z : α} (e : β) (h : H.IsLink e x y) (p : H.Walk y z) :
    IsKempeWalk H γ a b (.cons e h p) req ↔
      γ e x = req ∧ IsKempeWalk H γ a b p (kempePerm a b (γ e y)) :=
  (Iff.rfl)

theorem firstColorOfWalk_append_of_not_nil (γ : β → α → ℤ) (d₀ : ℤ) {x y z : α}
    {p : H.Walk x y} (hp : ¬ p.Nil) (q : H.Walk y z) :
    firstColorOfWalk γ d₀ (p.append q) = firstColorOfWalk γ d₀ p := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons e h p' =>
    rw [Graph.Walk.cons_append]
    rfl

theorem lastColorOfWalk_append_of_not_nil (γ : β → α → ℤ) (d₀ : ℤ) {x y z : α}
    (p : H.Walk x y) {q : H.Walk y z} (hq : ¬ q.Nil) :
    lastColorOfWalk γ d₀ (p.append q) = lastColorOfWalk γ d₀ q := by
  induction p with
  | nil => rw [Graph.Walk.nil_append]
  | cons e h p' ih =>
    cases p' with
    | nil =>
      rw [Graph.Walk.cons_append, Graph.Walk.nil_append]
      cases q with
      | nil => exact (hq .nil).elim
      | cons e' h' q' => rfl
    | cons e'' h'' p'' =>
      rw [Graph.Walk.cons_append, lastColorOfWalk_cons_of_not_nil _ _ _ _ (by simp)]
      exact ih hq

theorem nextColorOfWalk_append (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ) {x y z : α}
    (p : H.Walk x y) (q : H.Walk y z) :
    nextColorOfWalk H γ a b req (p.append q) =
      nextColorOfWalk H γ a b (nextColorOfWalk H γ a b req p) q := by
  induction p generalizing req with
  | nil => rw [Graph.Walk.nil_append, nextColorOfWalk_nil]
  | cons e h p' ih => simp [ih]

theorem isKempeWalk_append_iff (H : Graph α β) (γ : β → α → ℤ) (a b req : ℤ) {x y z : α}
    (p : H.Walk x y) (q : H.Walk y z) :
    IsKempeWalk H γ a b (p.append q) req ↔
      IsKempeWalk H γ a b p req ∧ IsKempeWalk H γ a b q (nextColorOfWalk H γ a b req p) := by
  induction p generalizing req with
  | nil => simp
  | cons e h p' ih =>
    simp only [Graph.Walk.cons_append, isKempeWalk_cons, nextColorOfWalk_cons, ih, and_assoc]

/-- Two colorings agreeing on all half-edges of a walk give identical first colors. -/
theorem firstColorOfWalk_congr {γ₁ γ₂ : β → α → ℤ} (d₀ : ℤ) {x y : α} {p : H.Walk x y}
    (hagree : ∀ e ∈ p.edges, ∀ v, H.Inc e v → γ₁ e v = γ₂ e v) :
    firstColorOfWalk γ₁ d₀ p = firstColorOfWalk γ₂ d₀ p := by
  cases p with
  | nil => rfl
  | cons e h p' => exact hagree e (by simp) _ h.inc_left

/-- Two colorings agreeing on all half-edges of a walk give identical last colors. -/
theorem lastColorOfWalk_congr {γ₁ γ₂ : β → α → ℤ} (d₀ : ℤ) {x y : α} {p : H.Walk x y}
    (hagree : ∀ e ∈ p.edges, ∀ v, H.Inc e v → γ₁ e v = γ₂ e v) :
    lastColorOfWalk γ₁ d₀ p = lastColorOfWalk γ₂ d₀ p := by
  induction p with
  | nil => rfl
  | cons e h p' ih =>
    cases p' with
    | nil => exact hagree e (by simp) _ h.inc_right
    | cons e' h' p'' =>
      rw [lastColorOfWalk_cons_cons, lastColorOfWalk_cons_cons]
      exact ih fun f hf v hv ↦
        hagree f (by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e hf) v hv

/-- Two colorings agreeing on all half-edges of a walk preserve `nextColorOfWalk`. -/
theorem nextColorOfWalk_congr {γ₁ γ₂ : β → α → ℤ} (a b req : ℤ) {x y : α} {p : H.Walk x y}
    (hagree : ∀ e ∈ p.edges, ∀ v, H.Inc e v → γ₁ e v = γ₂ e v) :
    nextColorOfWalk H γ₁ a b req p = nextColorOfWalk H γ₂ a b req p := by
  induction p generalizing req with
  | nil => rfl
  | cons e h p' ih =>
    simp only [nextColorOfWalk_cons, hagree e (by simp) _ h.inc_right]
    exact ih _ fun f hf v hv ↦ hagree f (by simp [hf]) v hv

/-- Two colorings agreeing on all half-edges of a walk preserve `IsKempeWalk`. -/
theorem isKempeWalk_congr {γ₁ γ₂ : β → α → ℤ} (a b req : ℤ) {x y : α} {p : H.Walk x y}
    (hagree : ∀ e ∈ p.edges, ∀ v, H.Inc e v → γ₁ e v = γ₂ e v) :
    IsKempeWalk H γ₁ a b p req ↔ IsKempeWalk H γ₂ a b p req := by
  induction p generalizing req with
  | nil => rfl
  | cons e h p' ih =>
    simp only [isKempeWalk_cons, hagree e (by simp) _ h.inc_left,
      hagree e (by simp) _ h.inc_right]
    exact and_congr_right fun _ ↦ ih _ fun f hf v hv ↦ hagree f (by simp [hf]) v hv

/-- Replacing `(a, b)` by parameters with the same `kempePerm` action preserves `IsKempeWalk`. -/
theorem isKempeWalk_perm_congr {a b a' b' req : ℤ} (γ : β → α → ℤ) {x y : α} {p : H.Walk x y}
    (hperm : ∀ z, kempePerm a b z = kempePerm a' b' z) :
    IsKempeWalk H γ a b p req ↔ IsKempeWalk H γ a' b' p req := by
  induction p generalizing req with
  | nil => rfl
  | cons e h p' ih =>
    simp only [isKempeWalk_cons, hperm]
    exact and_congr_right fun _ ↦ ih

/-- A nonempty walk decomposes as an initial prefix followed by its final edge. -/
theorem exists_append_toWalk_of_not_nil {x y : α} (p : H.Walk x y) (hp : ¬ p.Nil) :
    ∃ (w : α) (e : β) (h : H.IsLink e w y) (q : H.Walk x w),
      p = q.append h.toWalk := by
  induction p with
  | nil => exact (hp .nil).elim
  | @cons x u z e h p' ih =>
    cases p' with
    | nil => exact ⟨x, e, h, .nil, by rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.nil_append]⟩
    | cons e' h' p'' =>
      obtain ⟨w, eLast, hLast, q, hq⟩ := ih (by simp)
      refine ⟨w, eLast, hLast, .cons e h q, ?_⟩
      rw [hq, Graph.Walk.cons_append]

/-- Splitting a walk at the first edge satisfying a predicate `P`. -/
theorem exists_first_edge_split {x y : α} (p : H.Walk x y) (P : β → Prop)
    (hex : ∃ e ∈ p.edges, P e) :
    ∃ (u v : α) (e : β) (h : H.IsLink e u v) (p₁ : H.Walk x u) (p₂ : H.Walk v y),
      p = p₁.append (.cons e h p₂) ∧ P e ∧ ∀ f ∈ p₁.edges, ¬ P f := by
  classical
  induction p with
  | nil => simp at hex
  | @cons x w z e h p' ih =>
    by_cases hPe : P e
    · exact ⟨x, w, e, h, .nil, p', (Graph.Walk.nil_append _).symm, hPe, by simp⟩
    · have hex' : ∃ f ∈ p'.edges, P f := by
        obtain ⟨f, hf, hPf⟩ := hex
        simp only [Graph.Walk.edges_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact (hPe hPf).elim
        · exact ⟨f, hf', hPf⟩
      obtain ⟨u, v, e', h', p₁, p₂, hsplit, hPe', hnone⟩ := ih hex'
      refine ⟨u, v, e', h', .cons e h p₁, p₂, ?_, hPe', ?_⟩
      · rw [hsplit, Graph.Walk.cons_append]
      · intro f hf
        simp only [Graph.Walk.edges_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact hPe
        · exact hnone f hf'

/-- Splitting a walk at an edge `e ∈ p.edges`. -/
theorem exists_split_at_edge_of_mem_edges {x y : α} (p : H.Walk x y) {e : β}
    (he : e ∈ p.edges) :
    ∃ (u v : α) (h : H.IsLink e u v) (p₁ : H.Walk x u) (p₂ : H.Walk v y),
      p = p₁.append (.cons e h p₂) ∧ e ∉ p₁.edges := by
  obtain ⟨u, v, e', h', p₁, p₂, hsplit, rfl, hnone⟩ :=
    exists_first_edge_split p (fun f ↦ f = e) ⟨e, he, rfl⟩
  exact ⟨u, v, h', p₁, p₂, hsplit, fun hmem ↦ hnone _ hmem rfl⟩

/-- Every half-edge color along a Kempe walk starting with `req ∈ {a, b, -a, -b}` lies in
`{a, b, -a, -b}` when `γ` respects edge signs. -/
theorem IsKempeWalk.mem_four {Sg : SignedGraph α β}
    {k : ℕ} {γ : β → α → ℤ} (hγ : IsSignedEdgeColoring Sg k γ)
    {a b req : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hreq : req = a ∨ req = b ∨ req = -a ∨ req = -b)
    {x y : α} {p : Sg.graph.Walk x y}
    (hp : IsKempeWalk Sg.graph γ a b p req)
    {e : β} (he : e ∈ p.edges) {v : α} (hv : Sg.graph.Inc e v) :
    γ e v = a ∨ γ e v = b ∨ γ e v = -a ∨ γ e v = -b := by
  induction p generalizing req with
  | nil => simp at he
  | @cons x w z e₀ h₀ p' ih =>
    simp only [isKempeWalk_cons] at hp
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    have hx₀ : γ e₀ x = a ∨ γ e₀ x = b ∨ γ e₀ x = -a ∨ γ e₀ x = -b := hp.1 ▸ hreq
    have hw₀ : γ e₀ w = a ∨ γ e₀ w = b ∨ γ e₀ w = -a ∨ γ e₀ w = -b := by
      have hsc := hγ.sign_compat h₀.symm
      rw [hsc]
      cases Sg.sign e₀
      · simp only [signToInt_pos, neg_mul, one_mul]
        rcases hx₀ with h | h | h | h <;> simp [h]
      · simp only [signToInt_neg, neg_neg, one_mul]
        exact hx₀
    rcases he with rfl | he'
    · rcases hv.eq_or_eq_of_isLink h₀ with rfl | rfl
      · exact hx₀
      · exact hw₀
    · exact ih (kempePerm_mem_four ha hb hw₀) hp.2 he'

/-- Specialization of `IsKempeWalk.mem_four` to `Sg.deleteEdges F`. -/
theorem IsKempeWalk.mem_four_of_mem_edges {Sg : SignedGraph α β} {F : Set β}
    {k : ℕ} {γ : β → α → ℤ} (hγ : IsSignedEdgeColoring (Sg.deleteEdges F) k γ)
    {a b req : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hreq : req = a ∨ req = b ∨ req = -a ∨ req = -b)
    {x y : α} {p : (Sg.deleteEdges F).graph.Walk x y}
    (hp : IsKempeWalk (Sg.deleteEdges F).graph γ a b p req)
    {e : β} (he : e ∈ p.edges) {v : α} (hv : (Sg.deleteEdges F).graph.Inc e v) :
    γ e v = a ∨ γ e v = b ∨ γ e v = -a ∨ γ e v = -b :=
  hp.mem_four hγ ha hb hreq he hv

/-- In a Kempe trail on a multigraph, every incident half-edge of an edge in
the trail is either the first edge at `x`, the last edge at `y`, or is paired at `v` with a
distinct edge of the trail whose color at `v` is `kempePerm a b (γ e v)`. -/
theorem IsKempeWalk.inc_trail_cases {H : Graph α β} {γ : β → α → ℤ}
    {a b req : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {x y : α} {p : H.Walk x y}
    (htrail : p.IsTrail) (hkw : IsKempeWalk H γ a b p req)
    {e : β} (he : e ∈ p.edges) {v : α} (hv : H.Inc e v) :
    (v = x ∧ ∃ (y₁ : α) (h₁ : H.IsLink e x y₁) (q : H.Walk y₁ y),
        p = .cons e h₁ q ∧ γ e v = req) ∨
      (v = y ∧ ∃ (x₁ : α) (h₁ : H.IsLink e x₁ y) (q : H.Walk x x₁),
        p = q.append h₁.toWalk ∧ γ e v = lastColorOfWalk γ 0 p) ∨
      (∃ e' ∈ p.edges, e' ≠ e ∧ H.Inc e' v ∧ γ e' v = kempePerm a b (γ e v)) := by
  obtain ⟨u, w, h, p₁, p₂, rfl, hne₁⟩ := exists_split_at_edge_of_mem_edges p he
  rw [isKempeWalk_append_iff] at hkw
  have hkw₂ := hkw.2
  simp only [isKempeWalk_cons] at hkw₂
  have hnodup : (p₁.append (.cons e h p₂)).edges.Nodup :=
    (Graph.Walk.isTrail_def _).mp htrail
  rw [Graph.Walk.edges_append, Graph.Walk.edges_cons] at hnodup
  rcases hv.eq_or_eq_of_isLink h with rfl | rfl
  · cases p₁ with
    | nil =>
      left
      exact ⟨rfl, w, h, p₂, by rw [Graph.Walk.nil_append], hkw₂.1⟩
    | @cons x₀ z₀ _ e₀ h₀ p₁' =>
      right; right
      obtain ⟨wprev, eprev, hprev, qprev, hp₁eq⟩ :=
        exists_append_toWalk_of_not_nil (.cons e₀ h₀ p₁') (by simp)
      have hp₁ne : ¬ (qprev.append hprev.toWalk).Nil := by rw [← hp₁eq]; simp
      have hprev_ne : ¬ hprev.toWalk.Nil := by simp [Graph.IsLink.toWalk_eq_cons]
      rw [hp₁eq, nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hp₁ne,
        lastColorOfWalk_append_of_not_nil _ _ _ hprev_ne,
        Graph.IsLink.toWalk_eq_cons, lastColorOfWalk_singleton] at hkw₂
      have heprev_mem : eprev ∈ ((Graph.Walk.cons e₀ h₀ p₁').append (.cons e h p₂)).edges := by
        rw [Graph.Walk.edges_append, hp₁eq, Graph.Walk.edges_append]
        simp
      have heprev_ne : eprev ≠ e := by
        intro heq
        rw [hp₁eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk] at hnodup
        have hdisj := List.disjoint_of_nodup_append hnodup
        exact hdisj (a := e) (by simp [heq]) (by simp)
      refine ⟨eprev, heprev_mem, heprev_ne, hprev.inc_right, ?_⟩
      rw [hkw₂.1, kempePerm_invol ha hb]
  · cases p₂ with
    | nil =>
      right; left
      refine ⟨rfl, u, h, p₁, by rw [Graph.IsLink.toWalk_eq_cons], ?_⟩
      rw [lastColorOfWalk_append_of_not_nil _ _ _ (by simp), lastColorOfWalk_singleton]
    | @cons _ z₂ _ e₂ h₂ p₂' =>
      right; right
      have he₂_mem : e₂ ∈ (p₁.append (.cons e h (.cons e₂ h₂ p₂'))).edges := by
        rw [Graph.Walk.edges_append]
        simp
      have he₂_ne : e₂ ≠ e := by
        intro heq
        rw [List.nodup_append, Graph.Walk.edges_cons] at hnodup
        have hn2 : (e :: e₂ :: p₂'.edges).Nodup := hnodup.2.1
        simp only [List.nodup_cons, List.mem_cons] at hn2
        exact hn2.1 (Or.inl heq.symm)
      exact ⟨e₂, he₂_mem, he₂_ne, h₂.inc_left, hkw₂.2.1⟩

/-- Variant of `IsKempeWalk.inc_trail_cases` at the terminal vertex `y` when `e` is not the
final edge of the trail: then either `e` is the initial edge at `x = y`, or its paired edge `e'`
is also distinct from the final edge `e_last`. -/
theorem IsKempeWalk.inc_trail_cases_ne_last {H : Graph α β} [H.Loopless] {γ : β → α → ℤ}
    {a b req : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {x y w₀ : α} {p : H.Walk x y}
    (htrail : p.IsTrail) (hkw : IsKempeWalk H γ a b p req)
    {e_last : β} {h_last : H.IsLink e_last w₀ y} {q_last : H.Walk x w₀}
    (hp_last : p = q_last.append h_last.toWalk)
    {e : β} (he : e ∈ p.edges) (hv : H.Inc e y) (hne_last : e ≠ e_last) :
    (y = x ∧ ∃ (y₁ : α) (h₁ : H.IsLink e x y₁) (q : H.Walk y₁ y),
        p = .cons e h₁ q ∧ γ e y = req) ∨
      (∃ e' ∈ p.edges, e' ≠ e ∧ e' ≠ e_last ∧ H.Inc e' y ∧ γ e' y = kempePerm a b (γ e y)) := by
  obtain ⟨u, w, h, p₁, p₂, hp_split, hne₁⟩ := exists_split_at_edge_of_mem_edges p he
  subst hp_split
  rw [isKempeWalk_append_iff] at hkw
  have hkw₂ := hkw.2
  simp only [isKempeWalk_cons] at hkw₂
  have hnodup : (p₁.append (.cons e h p₂)).edges.Nodup :=
    (Graph.Walk.isTrail_def _).mp htrail
  have hgetLast : (p₁.append (.cons e h p₂)).edges.getLast? = some e_last := by
    rw [hp_last, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.getLast?_append]
    simp
  rcases hv.eq_or_eq_of_isLink h with rfl | rfl
  · cases p₁ with
    | nil =>
      left
      exact ⟨rfl, w, h, p₂, by rw [Graph.Walk.nil_append], hkw₂.1⟩
    | @cons x₀ z₀ _ e₀ h₀ p₁' =>
      right
      obtain ⟨wprev, eprev, hprev, qprev, hp₁eq⟩ :=
        exists_append_toWalk_of_not_nil (.cons e₀ h₀ p₁') (by simp)
      have hp₁ne : ¬ (qprev.append hprev.toWalk).Nil := by rw [← hp₁eq]; simp
      have hprev_ne : ¬ hprev.toWalk.Nil := by simp [Graph.IsLink.toWalk_eq_cons]
      rw [hp₁eq, nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hp₁ne,
        lastColorOfWalk_append_of_not_nil _ _ _ hprev_ne,
        Graph.IsLink.toWalk_eq_cons, lastColorOfWalk_singleton] at hkw₂
      have heprev_mem : eprev ∈ ((Graph.Walk.cons e₀ h₀ p₁').append (.cons e h p₂)).edges := by
        rw [Graph.Walk.edges_append, hp₁eq, Graph.Walk.edges_append]
        simp
      have heprev_ne : eprev ≠ e := by
        intro heq
        rw [Graph.Walk.edges_append, hp₁eq, Graph.Walk.edges_append,
          Graph.IsLink.edges_toWalk] at hnodup
        exact List.disjoint_of_nodup_append hnodup (a := e) (by simp [heq]) (by simp)
      have heprev_ne_last : eprev ≠ e_last := by
        have hlast_mem : e_last ∈ (e :: p₂.edges) := by
          rw [Graph.Walk.edges_append, List.getLast?_append_of_ne_nil _ (by simp),
            Graph.Walk.edges_cons] at hgetLast
          exact List.mem_of_getLast? hgetLast
        intro heq
        rw [Graph.Walk.edges_append, hp₁eq, Graph.Walk.edges_append,
          Graph.IsLink.edges_toWalk] at hnodup
        exact List.disjoint_of_nodup_append hnodup (a := e_last) (by simp [heq])
          (by simpa [Graph.Walk.edges_cons] using hlast_mem)
      refine ⟨eprev, heprev_mem, heprev_ne, heprev_ne_last, hprev.inc_right, ?_⟩
      rw [hkw₂.1, kempePerm_invol ha hb]
  · cases p₂ with
    | nil =>
      exfalso
      apply hne_last
      rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil] at hgetLast
      exact Option.some.inj (by simpa using hgetLast)
    | @cons _ z₂ _ e₂ h₂ p₂' =>
      right
      have he₂_mem : e₂ ∈ (p₁.append (.cons e h (.cons e₂ h₂ p₂'))).edges := by
        rw [Graph.Walk.edges_append]
        simp
      have he₂_ne : e₂ ≠ e := by
        intro heq
        rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_cons,
          List.nodup_append] at hnodup
        have hn2 : (e :: e₂ :: p₂'.edges).Nodup := hnodup.2.1
        simp only [List.nodup_cons, List.mem_cons] at hn2
        exact hn2.1 (Or.inl heq.symm)
      have he₂_ne_last : e₂ ≠ e_last := by
        cases p₂' with
        | nil => exact (H.not_isLoopAt e₂ _ h₂).elim
        | cons e₃ h₃ p₃ =>
          have hlast_mem : e_last ∈ (e₃ :: p₃.edges) := by
            rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_cons,
              Graph.Walk.edges_cons] at hgetLast
            have hl3 : (e₃ :: p₃.edges).getLast? = some e_last := by
              simpa [List.getLast?_append] using hgetLast
            exact List.mem_of_getLast? hl3
          intro heq
          rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_cons,
            Graph.Walk.edges_cons, List.nodup_append] at hnodup
          have hn2 : (e :: e₂ :: e₃ :: p₃.edges).Nodup := hnodup.2.1
          simp only [List.nodup_cons] at hn2
          exact hn2.2.1 (heq ▸ hlast_mem)
      exact ⟨e₂, he₂_mem, he₂_ne, he₂_ne_last, h₂.inc_left, hkw₂.2.1⟩

end KempeWalk

/-! ### Maximal signed Kempe chains (`df:kempe`) -/

section MaximalKempe

variable {α : Type u} {β : Type v}

/-- A walk `p : Sg.graph.Walk v₀ vₘ` is a maximal signed `a/b`-Kempe chain from `v₀` to `vₘ`
with respect to `γ` (`K_{a,b}^γ(v₀, vₘ)`) if `p` is a nonempty trail satisfying
`IsKempeWalk Sg.graph γ a b p b` such that no edge outside `p.edges` incident with `vₘ` has
color `kempePerm a b (lastColorOfWalk γ 0 p)` at `vₘ`. -/
structure IsMaximalKempeChain (Sg : SignedGraph α β) (γ : β → α → ℤ) (a b : ℤ)
    (v₀ vₘ : α) (p : Sg.graph.Walk v₀ vₘ) : Prop where
  /-- A Kempe chain contains at least one edge (starting with `b` at `v₀`). -/
  not_nil : ¬ p.Nil
  /-- A Kempe chain visits each edge at most once. -/
  isTrail : p.IsTrail
  /-- Successive half-edges along the trail alternate via `π_{a,b}`. -/
  isKempeWalk : IsKempeWalk Sg.graph γ a b p b
  /-- No edge outside `p` extends the chain at `vₘ`. -/
  maximal : ∀ e, Sg.graph.Inc e vₘ →
    γ e vₘ = kempePerm a b (lastColorOfWalk γ 0 p) → e ∈ p.edges

/-- Definitional unfolding of `IsMaximalKempeChain`. -/
theorem isMaximalKempeChain_def (Sg : SignedGraph α β) (γ : β → α → ℤ) (a b : ℤ)
    (v₀ vₘ : α) (p : Sg.graph.Walk v₀ vₘ) :
    IsMaximalKempeChain Sg γ a b v₀ vₘ p ↔
      ¬ p.Nil ∧ p.IsTrail ∧ IsKempeWalk Sg.graph γ a b p b ∧
        ∀ e, Sg.graph.Inc e vₘ → γ e vₘ = kempePerm a b (lastColorOfWalk γ 0 p) → e ∈ p.edges :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section ChainAPI

variable {Sg : SignedGraph α β} {k : ℕ} {γ : β → α → ℤ} {a b : ℤ} {v₀ vₘ : α}
variable {p : Sg.graph.Walk v₀ vₘ}

/-- Every half-edge color along a maximal `a/b`-Kempe chain lies in `{a, b, -a, -b}`. -/
theorem IsMaximalKempeChain.mem_four (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {e : β} (he : e ∈ p.edges) {v : α} (hv : Sg.graph.Inc e v) :
    γ e v = a ∨ γ e v = b ∨ γ e v = -a ∨ γ e v = -b :=
  hp.isKempeWalk.mem_four hγ ha0 hb0 (Or.inr (Or.inl rfl)) he hv

/-- The last edge of a maximal Kempe chain is incident with `vₘ` and carries color
`lastColorOfWalk γ 0 p` at `vₘ`. -/
theorem IsMaximalKempeChain.exists_last_edge (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p) :
    ∃ (w₀ : α) (e_last : β) (h_last : Sg.graph.IsLink e_last w₀ vₘ)
      (q_last : Sg.graph.Walk v₀ w₀),
      p = q_last.append h_last.toWalk ∧ e_last ∈ p.edges ∧
        γ e_last vₘ = lastColorOfWalk γ 0 p := by
  obtain ⟨w₀, e_last, h_last, q_last, hpeq⟩ := exists_append_toWalk_of_not_nil p hp.not_nil
  refine ⟨w₀, e_last, h_last, q_last, hpeq, ?_, ?_⟩
  · rw [hpeq, Graph.Walk.edges_append]
    simp
  · conv_rhs => rw [hpeq]
    rw [lastColorOfWalk_append_of_not_nil _ _ _ (by simp [Graph.IsLink.toWalk_eq_cons]),
      Graph.IsLink.toWalk_eq_cons, lastColorOfWalk_singleton]

/-- The first edge of a maximal Kempe chain is incident with `v₀` and carries color `b` at `v₀`. -/
theorem IsMaximalKempeChain.exists_first_edge (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p) :
    ∃ (v₁ : α) (e₁ : β) (h₁ : Sg.graph.IsLink e₁ v₀ v₁) (q : Sg.graph.Walk v₁ vₘ),
      p = .cons e₁ h₁ q ∧ e₁ ∈ p.edges ∧ γ e₁ v₀ = b := by
  cases hp_eq : p with
  | nil => exact (hp.not_nil (hp_eq ▸ .nil)).elim
  | cons e₁ h₁ q =>
    have hkw := hp.isKempeWalk
    rw [hp_eq, isKempeWalk_cons] at hkw
    refine ⟨_, e₁, h₁, q, rfl, ?_, hkw.1⟩
    simp

/-- The last half-edge color `lastColorOfWalk γ 0 p` belongs to `{a, b, -a, -b}` and to
`colorSet k`. -/
theorem IsMaximalKempeChain.lastColor_mem_four (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    lastColorOfWalk γ 0 p = a ∨ lastColorOfWalk γ 0 p = b ∨
      lastColorOfWalk γ 0 p = -a ∨ lastColorOfWalk γ 0 p = -b := by
  obtain ⟨_, e_last, h_last, _, _, he_mem, hcol⟩ := hp.exists_last_edge
  rw [← hcol]
  exact hp.mem_four hγ ha0 hb0 he_mem h_last.inc_right

/-- Under a valid `k`-edge-coloring, `lastColorOfWalk γ 0 p ∈ colorSet k`. -/
theorem IsMaximalKempeChain.lastColor_mem_colorSet (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (hγ : IsSignedEdgeColoring Sg k γ) : lastColorOfWalk γ 0 p ∈ colorSet k := by
  obtain ⟨_, e_last, h_last, _, _, _, hcol⟩ := hp.exists_last_edge
  rw [← hcol]
  exact hγ.mem_colorSet h_last.inc_right

/-- Maximality implies that `kempePerm a b (lastColorOfWalk γ 0 p)` is missing at the terminal
vertex `vₘ` before the swap. -/
theorem IsMaximalKempeChain.kempePerm_last_mem_missingColors [Sg.graph.Loopless]
    [Finite E(Sg.graph)] (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (hγ : IsSignedEdgeColoring Sg k γ)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    kempePerm a b (lastColorOfWalk γ 0 p) ∈ missingColors Sg.graph k γ vₘ := by
  have hbk : b ∈ colorSet k := presentColors_subset_colorSet hγ v₀ hb
  have hak : a ∈ colorSet k := mem_colorSet_of_mem_missingColors ha
  have hab : a ≠ b := by
    obtain ⟨_, e₁, h₁, _, _, _, hc₁⟩ := hp.exists_first_edge
    intro heq
    exact (mem_missingColors_iff.mp ha).2 _ h₁.inc_left (hc₁.trans heq.symm)
  rw [mem_missingColors_iff]
  refine ⟨(kempePerm_mem_colorSet_iff hak hbk ha0 hb0).mpr (hp.lastColor_mem_colorSet hγ), ?_⟩
  intro e he hcol
  have he_mem : e ∈ p.edges := hp.maximal e he hcol
  obtain ⟨w₀, e_last, h_last, q_last, hpeq, _, hlast_col⟩ := hp.exists_last_edge
  by_cases he_last : e = e_last
  · rw [he_last, hlast_col] at hcol
    exact kempePerm_ne_self_of_mem hab ha0 hb0 (hp.lastColor_mem_four hγ ha0 hb0) hcol.symm
  · rcases hp.isKempeWalk.inc_trail_cases_ne_last ha0 hb0 hp.isTrail hpeq he_mem he he_last with
        ⟨rfl, y₁, h₁, q, _, hfirst⟩ | ⟨e', he'_mem, _, he'_ne_last, he'_v, he'_col⟩
    · have hc : kempePerm a b (lastColorOfWalk γ 0 p) = b := hcol.symm.trans hfirst
      have hc' : lastColorOfWalk γ 0 p = a := by
        have := congrArg (kempePerm a b) hc
        simpa [kempePerm_invol ha0 hb0, kempePerm_apply_right] using this
      rw [← hlast_col] at hc'
      exact (mem_missingColors_iff.mp ha).2 _ h_last.inc_right hc'
    · rw [hcol, kempePerm_invol ha0 hb0, ← hlast_col] at he'_col
      exact he'_ne_last (hγ.inj_at_vertex he'_v h_last.inc_right he'_col)

private theorem kempe_extend_aux {Sg : SignedGraph α β} [Finite E(Sg.graph)]
    {γ : β → α → ℤ} {a b : ℤ} {v₀ : α}
    (n : ℕ) {w : α} (p : Sg.graph.Walk v₀ w)
    (hne : ¬ p.Nil) (htrail : p.IsTrail) (hkw : IsKempeWalk Sg.graph γ a b p b)
    (hn : Nat.card E(Sg.graph) - p.edges.length ≤ n) :
    ∃ (vₘ : α) (p' : Sg.graph.Walk v₀ vₘ), IsMaximalKempeChain Sg γ a b v₀ vₘ p' := by
  classical
  induction n generalizing w p with
  | zero =>
    refine ⟨w, p, hne, htrail, hkw, ?_⟩
    intro e he hcol
    by_contra he_notMem
    have hsub : insert e p.edges.toFinset ⊆ (Set.toFinite E(Sg.graph)).toFinset := by
      intro f hf
      simp only [Finset.mem_insert, List.mem_toFinset] at hf
      rw [Set.Finite.mem_toFinset]
      rcases hf with rfl | hf
      · exact he.edge_mem
      · exact p.edges_subset_edgeSet hf
    have hcard : (insert e p.edges.toFinset).card ≤ Nat.card E(Sg.graph) := by
      rw [Nat.card_coe_set_eq]
      have hle : (insert e p.edges.toFinset).card ≤ (Set.toFinite E(Sg.graph)).toFinset.card :=
        Finset.card_le_card hsub
      have heq : (Set.toFinite E(Sg.graph)).toFinset.card = E(Sg.graph).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hle.trans_eq heq
    have hlen : (insert e p.edges.toFinset).card = p.edges.length + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa using he_notMem),
        List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def _).mp htrail)]
    omega
  | succ m ih =>
    by_cases hmax : ∀ e, Sg.graph.Inc e w →
        γ e w = kempePerm a b (lastColorOfWalk γ 0 p) → e ∈ p.edges
    · exact ⟨w, p, hne, htrail, hkw, hmax⟩
    · push Not at hmax
      obtain ⟨e, hew, he_col, he_notMem⟩ := hmax
      obtain ⟨w', hw'⟩ := hew
      let p' : Sg.graph.Walk v₀ w' := p.append hw'.toWalk
      have hp'_ne : ¬ p'.Nil := fun hnil ↦ by
        have hlen : p'.length = 0 := (Graph.Walk.length_eq_zero_iff).mpr hnil
        simp [p'] at hlen
      have hp'_trail : p'.IsTrail := by
        rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk,
          List.nodup_append]
        exact ⟨(Graph.Walk.isTrail_def _).mp htrail, List.nodup_singleton e,
          fun f hf b hb hfe ↦ by
            simp only [List.mem_singleton] at hb
            exact he_notMem ((hb ▸ hfe) ▸ hf)⟩
      have hp'_kw : IsKempeWalk Sg.graph γ a b p' b := by
        rw [isKempeWalk_append_iff]
        refine ⟨hkw, ?_⟩
        simp only [Graph.IsLink.toWalk_eq_cons, isKempeWalk_cons, isKempeWalk_nil, and_true]
        rw [nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hne]
        exact he_col
      have hp'_len : p'.edges.length = p.edges.length + 1 := by
        simp [p', Graph.Walk.edges_append]
      exact ih p' hp'_ne hp'_trail hp'_kw (by omega)

/-- Existence of a maximal signed `a/b`-Kempe chain `K_{a,b}^γ(v₀, vₘ)` whenever `b ∈ C_γ(v₀)`. -/
theorem exists_kempeChain (Sg : SignedGraph α β) [Finite E(Sg.graph)]
    (γ : β → α → ℤ) (a b : ℤ) (v₀ : α) (hb : b ∈ presentColors Sg.graph γ v₀) :
    ∃ (vₘ : α) (p : Sg.graph.Walk v₀ vₘ), IsMaximalKempeChain Sg γ a b v₀ vₘ p := by
  obtain ⟨e₁, he₁, hc₁⟩ := mem_presentColors_iff.mp hb
  obtain ⟨v₁, h₁⟩ := he₁
  let p₀ : Sg.graph.Walk v₀ v₁ := h₁.toWalk
  have hp₀_ne : ¬ p₀.Nil := by simp [p₀, Graph.IsLink.toWalk_eq_cons]
  have hp₀_trail : p₀.IsTrail := by simp [p₀, Graph.Walk.isTrail_def]
  have hp₀_kw : IsKempeWalk Sg.graph γ a b p₀ b := by
    simp [p₀, Graph.IsLink.toWalk_eq_cons, hc₁]
  exact kempe_extend_aux (Nat.card E(Sg.graph)) p₀ hp₀_ne hp₀_trail hp₀_kw (Nat.sub_le _ _)

/-- The canonical terminal vertex `vₘ` of the signed Kempe chain `K_{a,b}^γ(v₀, vₘ)`. -/
noncomputable def kempeChainEnd (Sg : SignedGraph α β) [Finite E(Sg.graph)]
    (γ : β → α → ℤ) (a b : ℤ) (v₀ : α) (hb : b ∈ presentColors Sg.graph γ v₀) : α :=
  (exists_kempeChain Sg γ a b v₀ hb).choose

/-- The canonical walk representing `K_{a,b}^γ(v₀, vₘ)`. -/
noncomputable def kempeChainWalk (Sg : SignedGraph α β) [Finite E(Sg.graph)]
    (γ : β → α → ℤ) (a b : ℤ) (v₀ : α) (hb : b ∈ presentColors Sg.graph γ v₀) :
    Sg.graph.Walk v₀ (kempeChainEnd Sg γ a b v₀ hb) :=
  (exists_kempeChain Sg γ a b v₀ hb).choose_spec.choose

/-- `kempeChainWalk` satisfies `IsMaximalKempeChain`. -/
theorem kempeChainWalk_spec (Sg : SignedGraph α β) [Finite E(Sg.graph)]
    (γ : β → α → ℤ) (a b : ℤ) (v₀ : α) (hb : b ∈ presentColors Sg.graph γ v₀) :
    IsMaximalKempeChain Sg γ a b v₀ (kempeChainEnd Sg γ a b v₀ hb)
      (kempeChainWalk Sg γ a b v₀ hb) :=
  (exists_kempeChain Sg γ a b v₀ hb).choose_spec.choose_spec

private theorem kempeChain_unique_aux {Sg : SignedGraph α β} {k : ℕ} {γ : β → α → ℤ}
    (hγ : IsSignedEdgeColoring Sg k γ) {a b req : ℤ} {v₀ : α} :
    ∀ (n : ℕ) {x v₁ v₂ : α} (pref : Sg.graph.Walk v₀ x)
      (q₁ : Sg.graph.Walk x v₁) (q₂ : Sg.graph.Walk x v₂),
      q₁.length + q₂.length ≤ n →
      (¬ pref.Nil ∨ (¬ q₁.Nil ∧ ¬ q₂.Nil)) →
      (pref.append q₁).IsTrail → (pref.append q₂).IsTrail →
      IsKempeWalk Sg.graph γ a b (pref.append q₁) req →
      IsKempeWalk Sg.graph γ a b (pref.append q₂) req →
      (∀ e, Sg.graph.Inc e v₁ →
        γ e v₁ = kempePerm a b (lastColorOfWalk γ 0 (pref.append q₁)) →
        e ∈ (pref.append q₁).edges) →
      (∀ e, Sg.graph.Inc e v₂ →
        γ e v₂ = kempePerm a b (lastColorOfWalk γ 0 (pref.append q₂)) →
        e ∈ (pref.append q₂).edges) →
      ∃ hv : v₁ = v₂, q₂ = q₁.copy rfl hv := by
  intro n
  induction n with
  | zero =>
    intro x v₁ v₂ pref q₁ q₂ hlen _ _ _ _ _ _ _
    have hq₁ : q₁.length = 0 := by omega
    have hq₂ : q₂.length = 0 := by omega
    cases q₁ with
    | nil =>
      cases q₂ with
      | nil => exact ⟨rfl, by simp⟩
      | cons _ _ _ => simp at hq₂
    | cons _ _ _ => simp at hq₁
  | succ m ih =>
    intro x v₁ v₂ pref q₁ q₂ hlen hne ht₁ ht₂ hkw₁ hkw₂ hmax₁ hmax₂
    cases q₁ with
    | nil =>
      cases q₂ with
      | nil => exact ⟨rfl, by simp⟩
      | cons e₂ h₂ q₂' =>
        exfalso
        have hpref : ¬ pref.Nil := hne.elim id fun h ↦ (h.1 .nil).elim
        rw [isKempeWalk_append_iff] at hkw₂
        have hk₂ := hkw₂.2
        simp only [isKempeWalk_cons] at hk₂
        rw [nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hpref] at hk₂
        simp only [Graph.Walk.append_nil] at hmax₁
        have he₂_mem : e₂ ∈ pref.edges := hmax₁ e₂ h₂.inc_left hk₂.1
        rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons,
          List.nodup_append] at ht₂
        exact ht₂.2.2 e₂ he₂_mem e₂ (by simp) rfl
    | @cons _ y₁ _ e₁ h₁ q₁' =>
      cases q₂ with
      | nil =>
        exfalso
        have hpref : ¬ pref.Nil := hne.elim id fun h ↦ (h.2 .nil).elim
        rw [isKempeWalk_append_iff] at hkw₁
        have hk₁ := hkw₁.2
        simp only [isKempeWalk_cons] at hk₁
        rw [nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hpref] at hk₁
        simp only [Graph.Walk.append_nil] at hmax₂
        have he₁_mem : e₁ ∈ pref.edges := hmax₂ e₁ h₁.inc_left hk₁.1
        rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons,
          List.nodup_append] at ht₁
        exact ht₁.2.2 e₁ he₁_mem e₁ (by simp) rfl
      | @cons _ y₂ _ e₂ h₂ q₂' =>
        have hk₁ := ((isKempeWalk_append_iff _ _ _ _ _ _ _).mp hkw₁).2
        have hk₂ := ((isKempeWalk_append_iff _ _ _ _ _ _ _).mp hkw₂).2
        simp only [isKempeWalk_cons] at hk₁ hk₂
        have heq_e : e₁ = e₂ :=
          hγ.inj_at_vertex h₁.inc_left h₂.inc_left (hk₁.1.trans hk₂.1.symm)
        subst heq_e
        have heq_y : y₁ = y₂ := h₁.right_unique h₂
        subst heq_y
        have hstep₁ : Graph.Walk.cons e₁ h₁ q₁' = h₁.toWalk.append q₁' := by
          rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append]
        have hrew₁ : pref.append (.cons e₁ h₁ q₁') = (pref.append h₁.toWalk).append q₁' := by
          rw [hstep₁, Graph.Walk.append_assoc]
        have hstep₂ : Graph.Walk.cons e₁ h₂ q₂' = h₁.toWalk.append q₂' := by
          rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append]
        have hrew₂ : pref.append (.cons e₁ h₂ q₂') = (pref.append h₁.toWalk).append q₂' := by
          rw [hstep₂, Graph.Walk.append_assoc]
        have hpref'_ne : ¬ (pref.append h₁.toWalk).Nil := fun hnil ↦ by
          have hl : (pref.append h₁.toWalk).length = 0 :=
            (Graph.Walk.length_eq_zero_iff).mpr hnil
          simp at hl
        have hlen' : q₁'.length + q₂'.length ≤ m := by
          rw [Graph.Walk.length_cons, Graph.Walk.length_cons] at hlen
          omega
        obtain ⟨hv, hqeq⟩ := ih (pref.append h₁.toWalk) q₁' q₂' hlen' (Or.inl hpref'_ne)
          (hrew₁ ▸ ht₁) (hrew₂ ▸ ht₂) (hrew₁ ▸ hkw₁) (hrew₂ ▸ hkw₂)
          (fun e he hcol ↦ by
            rw [← hrew₁] at hcol
            rw [← hrew₁]
            exact hmax₁ e he hcol)
          (fun e he hcol ↦ by
            rw [← hrew₂] at hcol
            rw [← hrew₂]
            exact hmax₂ e he hcol)
        refine ⟨hv, ?_⟩
        subst hv
        simpa using congrArg (Graph.Walk.cons e₁ h₁) hqeq

/-- Uniqueness of maximal signed `a/b`-Kempe chains: any two maximal `a/b`-chains from `v₀`
under `γ` terminate at the same vertex and traverse the identical walk. -/
theorem kempeChain_unique {Sg : SignedGraph α β} {k : ℕ} {γ : β → α → ℤ}
    (hγ : IsSignedEdgeColoring Sg k γ) {a b : ℤ} {v₀ v₁ v₂ : α}
    {p₁ : Sg.graph.Walk v₀ v₁} {p₂ : Sg.graph.Walk v₀ v₂}
    (hp₁ : IsMaximalKempeChain Sg γ a b v₀ v₁ p₁)
    (hp₂ : IsMaximalKempeChain Sg γ a b v₀ v₂ p₂) :
    ∃ hv : v₁ = v₂, p₂ = p₁.copy rfl hv :=
  kempeChain_unique_aux hγ (p₁.length + p₂.length) .nil p₁ p₂ (Nat.le_refl _)
    (Or.inr ⟨hp₁.not_nil, hp₂.not_nil⟩)
    (by simpa using hp₁.isTrail) (by simpa using hp₂.isTrail)
    (by simpa using hp₁.isKempeWalk) (by simpa using hp₂.isKempeWalk)
    (by simpa using hp₁.maximal) (by simpa using hp₂.maximal)

end ChainAPI

end MaximalKempe

/-! ### Swapping on a Kempe chain (`le:swap`) -/

section SwapOnWalk

variable {α : Type u} {β : Type v}

/-- Swap the colors along walk `p` using `kempePerm a b`, leaving all other edges unchanged. -/
noncomputable def swapOnWalk {H : Graph α β} (γ : β → α → ℤ) (a b : ℤ) {x y : α}
    (p : H.Walk x y) : β → α → ℤ :=
  fun e v ↦
    @ite _ (e ∈ p.edges) (Classical.propDecidable _) (kempePerm a b (γ e v)) (γ e v)

/-- Definitional unfolding of `swapOnWalk`. -/
theorem swapOnWalk_def {H : Graph α β} (γ : β → α → ℤ) (a b : ℤ) {x y : α}
    (p : H.Walk x y) :
    swapOnWalk γ a b p =
      fun e v ↦
        @ite _ (e ∈ p.edges) (Classical.propDecidable _) (kempePerm a b (γ e v)) (γ e v) :=
  (rfl)

/-- On any edge not traversed by `p`, `swapOnWalk` leaves half-edge colors unchanged. -/
@[simp]
theorem swapOnWalk_eq_of_notMem {H : Graph α β} (γ : β → α → ℤ) (a b : ℤ) {x y : α}
    {p : H.Walk x y} {e : β} (he : e ∉ p.edges) (v : α) :
    swapOnWalk γ a b p e v = γ e v := by
  rw [swapOnWalk_def]
  dsimp only
  split
  · contradiction
  · rfl

/-- On any edge traversed by `p`, `swapOnWalk` applies `kempePerm a b`. -/
@[simp]
theorem swapOnWalk_eq_of_mem {H : Graph α β} (γ : β → α → ℤ) (a b : ℤ) {x y : α}
    {p : H.Walk x y} {e : β} (he : e ∈ p.edges) (v : α) :
    swapOnWalk γ a b p e v = kempePerm a b (γ e v) := by
  rw [swapOnWalk_def]
  dsimp only
  split
  · rfl
  · contradiction

/-- Swapping on a maximal `a/b`-Kempe chain yields a valid `k`-edge-coloring of `Sg`
(Lemma `le:swap`). -/
theorem IsSignedEdgeColoring.swap_of_isMaximalKempeChain {Sg : SignedGraph α β}
    [Finite E(Sg.graph)] {k : ℕ} {γ : β → α → ℤ}
    (hγ : IsSignedEdgeColoring Sg k γ) {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {v₀ vₘ : α} {p : Sg.graph.Walk v₀ vₘ}
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀) :
    IsSignedEdgeColoring Sg k (swapOnWalk γ a b p) := by
  have hak : a ∈ colorSet k := mem_colorSet_of_mem_missingColors ha
  have hbk : b ∈ colorSet k := presentColors_subset_colorSet hγ v₀ hb
  refine ⟨?_, ?_, ?_⟩
  · intro e v hev
    by_cases he : e ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ he]
      exact (kempePerm_mem_colorSet_iff hak hbk ha0 hb0).mpr (hγ.mem_colorSet hev)
    · rw [swapOnWalk_eq_of_notMem _ _ _ he]
      exact hγ.mem_colorSet hev
  · intro v e₁ e₂ he₁ he₂ hcol
    by_cases h1 : e₁ ∈ p.edges <;> by_cases h2 : e₂ ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ h1, swapOnWalk_eq_of_mem _ _ _ h2] at hcol
      exact hγ.inj_at_vertex he₁ he₂ (kempePerm_injective ha0 hb0 hcol)
    · exfalso
      rw [swapOnWalk_eq_of_mem _ _ _ h1, swapOnWalk_eq_of_notMem _ _ _ h2] at hcol
      rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail h1 he₁ with
          ⟨rfl, _, _, _, _, hfirst⟩ | ⟨rfl, _, _, _, _, hlast⟩ | ⟨e', he', _, he'v, he'col⟩
      · rw [hfirst, kempePerm_apply_right] at hcol
        exact (mem_missingColors_iff.mp ha).2 _ he₂ hcol.symm
      · rw [hlast] at hcol
        exact h2 (hp.maximal e₂ he₂ hcol.symm)
      · rw [← he'col] at hcol
        exact h2 (hγ.inj_at_vertex he'v he₂ hcol ▸ he')
    · exfalso
      rw [swapOnWalk_eq_of_notMem _ _ _ h1, swapOnWalk_eq_of_mem _ _ _ h2] at hcol
      rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail h2 he₂ with
          ⟨rfl, _, _, _, _, hfirst⟩ | ⟨rfl, _, _, _, _, hlast⟩ | ⟨e', he', _, he'v, he'col⟩
      · rw [hfirst, kempePerm_apply_right] at hcol
        exact (mem_missingColors_iff.mp ha).2 _ he₁ hcol
      · rw [hlast] at hcol
        exact h1 (hp.maximal e₁ he₁ hcol)
      · rw [← he'col] at hcol
        exact h1 (hγ.inj_at_vertex he₁ he'v hcol ▸ he')
    · rw [swapOnWalk_eq_of_notMem _ _ _ h1, swapOnWalk_eq_of_notMem _ _ _ h2] at hcol
      exact hγ.inj_at_vertex he₁ he₂ hcol
  · intro e x y hxy
    by_cases he : e ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ he, swapOnWalk_eq_of_mem _ _ _ he,
        hγ.sign_compat hxy, kempePerm_neg_signToInt_mul ha0 hb0]
    · rw [swapOnWalk_eq_of_notMem _ _ _ he, swapOnWalk_eq_of_notMem _ _ _ he]
      exact hγ.sign_compat hxy

/-- Swapping on a maximal `a/b`-Kempe chain preserves zero-freeness. -/
theorem IsZeroFreeSignedEdgeColoring.swap_of_isMaximalKempeChain {Sg : SignedGraph α β}
    [Finite E(Sg.graph)] {k : ℕ} {γ : β → α → ℤ}
    (hγ : IsZeroFreeSignedEdgeColoring Sg k γ) {a b : ℤ}
    {v₀ vₘ : α} {p : Sg.graph.Walk v₀ vₘ}
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀) :
    IsZeroFreeSignedEdgeColoring Sg k (swapOnWalk γ a b p) :=
  (isZeroFreeSignedEdgeColoring_def Sg k (swapOnWalk γ a b p)).mpr
    (And.intro hγ.even (hγ.coloring.swap_of_isMaximalKempeChain
      (ne_zero_of_mem_missingColors_of_even hγ.even ha)
      (ne_zero_of_mem_colorSet_of_even hγ.even (presentColors_subset_colorSet hγ.coloring v₀ hb))
      hp ha hb))

section SwapPresentColors

variable {Sg : SignedGraph α β} [Finite E(Sg.graph)]
variable {k : ℕ} {γ : β → α → ℤ} {a b : ℤ} {v₀ vₘ : α} {p : Sg.graph.Walk v₀ vₘ}

/-- Lemma `le:swap` (1): at any vertex `v ∉ {v₀, vₘ}`, swapping on `p` preserves `C_γ(v)`. -/
theorem swapOnWalk_presentColors_of_ne (_hγ : IsSignedEdgeColoring Sg k γ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    {v : α} (hv0 : v ≠ v₀) (hvm : v ≠ vₘ) :
    presentColors Sg.graph (swapOnWalk γ a b p) v = presentColors Sg.graph γ v := by
  ext c
  rw [mem_presentColors_iff, mem_presentColors_iff]
  constructor
  · rintro ⟨e, he, hcol⟩
    by_cases hem : e ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ hem] at hcol
      rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail hem he with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨e', _, _, he'v, he'col⟩
      · exact (hv0 rfl).elim
      · exact (hvm rfl).elim
      · exact ⟨e', he'v, he'col.trans hcol⟩
    · rw [swapOnWalk_eq_of_notMem _ _ _ hem] at hcol
      exact ⟨e, he, hcol⟩
  · rintro ⟨e, he, hcol⟩
    by_cases hem : e ∈ p.edges
    · rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail hem he with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨e', he', _, he'v, he'col⟩
      · exact (hv0 rfl).elim
      · exact (hvm rfl).elim
      · refine ⟨e', he'v, ?_⟩
        rw [swapOnWalk_eq_of_mem _ _ _ he', he'col, kempePerm_invol ha0 hb0, hcol]
    · exact ⟨e, he, by rw [swapOnWalk_eq_of_notMem _ _ _ hem, hcol]⟩

/-- At any vertex `v ∉ {v₀, vₘ}`, swapping on `p` preserves `\overline{C}_γ(v)`. -/
theorem swapOnWalk_missingColors_of_ne (hγ : IsSignedEdgeColoring Sg k γ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    {v : α} (hv0 : v ≠ v₀) (hvm : v ≠ vₘ) :
    missingColors Sg.graph k (swapOnWalk γ a b p) v = missingColors Sg.graph k γ v := by
  rw [missingColors_def, missingColors_def,
    swapOnWalk_presentColors_of_ne hγ ha0 hb0 hp hv0 hvm]

/-- Lemma `le:swap` (2) at `v₀`: when `v₀ ≠ vₘ`, swapping replaces `b` with `a` in `C_γ(v₀)`. -/
theorem swapOnWalk_presentColors_of_ne_ends_start (hγ : IsSignedEdgeColoring Sg k γ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hne : v₀ ≠ vₘ) :
    presentColors Sg.graph (swapOnWalk γ a b p) v₀ =
      insert a (presentColors Sg.graph γ v₀ \ {b}) := by
  obtain ⟨v₁, e₁, h₁, q₁, _, he₁_mem, he₁_col⟩ := hp.exists_first_edge
  ext c
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, mem_presentColors_iff]
  constructor
  · rintro ⟨e, he, hcol⟩
    by_cases hem : e ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ hem] at hcol
      rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail hem he with
          ⟨_, _, _, _, _, hfirst⟩ | ⟨rfl, _⟩ | ⟨e', _, he'_ne, he'v, he'col⟩
      · left; exact hcol.symm.trans (hfirst ▸ kempePerm_apply_right a b)
      · exact (hne rfl).elim
      · right
        refine ⟨⟨e', he'v, he'col.trans hcol⟩, ?_⟩
        intro hcb
        have hce : γ e v₀ = kempePerm a b b := by
          have h1 : kempePerm a b (γ e v₀) = b := hcol.trans hcb
          have := congrArg (kempePerm a b) h1
          simpa [kempePerm_invol ha0 hb0] using this
        rw [kempePerm_apply_right] at hce
        exact (mem_missingColors_iff.mp ha).2 _ he hce
    · rw [swapOnWalk_eq_of_notMem _ _ _ hem] at hcol
      right
      refine ⟨⟨e, he, hcol⟩, fun hcb ↦ hem ?_⟩
      have he_eq : e = e₁ := hγ.inj_at_vertex he h₁.inc_left (hcol.trans (hcb ▸ he₁_col.symm))
      exact he_eq ▸ he₁_mem
  · rintro (rfl | ⟨⟨e, he, hcol⟩, hcb⟩)
    · refine ⟨e₁, h₁.inc_left, ?_⟩
      rw [swapOnWalk_eq_of_mem _ _ _ he₁_mem, he₁_col, kempePerm_apply_right]
    · by_cases hem : e ∈ p.edges
      · rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail hem he with
            ⟨_, _, _, _, _, hfirst⟩ | ⟨rfl, _⟩ | ⟨e', he', _, he'v, he'col⟩
        · exact (hcb (hcol.symm.trans hfirst)).elim
        · exact (hne rfl).elim
        · refine ⟨e', he'v, ?_⟩
          rw [swapOnWalk_eq_of_mem _ _ _ he', he'col, kempePerm_invol ha0 hb0, hcol]
      · exact ⟨e, he, by rw [swapOnWalk_eq_of_notMem _ _ _ hem, hcol]⟩

/-- Lemma `le:swap` (2) at `vₘ`: when `v₀ ≠ vₘ`, swapping replaces `z = lastColorOfWalk γ 0 p`
with `kempePerm a b z` in `C_γ(vₘ)`. -/
theorem swapOnWalk_presentColors_of_ne_ends_end [Sg.graph.Loopless]
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀)
    (hne : v₀ ≠ vₘ) :
    presentColors Sg.graph (swapOnWalk γ a b p) vₘ =
      insert (kempePerm a b (lastColorOfWalk γ 0 p))
        (presentColors Sg.graph γ vₘ \ {lastColorOfWalk γ 0 p}) := by
  obtain ⟨w₀, e_last, h_last, q_last, _, he_last_mem, he_last_col⟩ := hp.exists_last_edge
  have hmiss : kempePerm a b (lastColorOfWalk γ 0 p) ∈ missingColors Sg.graph k γ vₘ :=
    hp.kempePerm_last_mem_missingColors hγ ha hb ha0 hb0
  ext c
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, mem_presentColors_iff]
  constructor
  · rintro ⟨e, he, hcol⟩
    by_cases hem : e ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ hem] at hcol
      rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail hem he with
          ⟨rfl, _⟩ | ⟨_, _, _, _, _, hlast⟩ | ⟨e', _, _, he'v, he'col⟩
      · exact (hne rfl).elim
      · left; exact hcol.symm.trans (congrArg (kempePerm a b) hlast)
      · right
        refine ⟨⟨e', he'v, he'col.trans hcol⟩, fun hcz ↦ ?_⟩
        have hce : γ e vₘ = kempePerm a b (lastColorOfWalk γ 0 p) := by
          have h1 : kempePerm a b (γ e vₘ) = lastColorOfWalk γ 0 p := hcol.trans hcz
          have := congrArg (kempePerm a b) h1
          simpa [kempePerm_invol ha0 hb0] using this
        exact (mem_missingColors_iff.mp hmiss).2 _ he hce
    · rw [swapOnWalk_eq_of_notMem _ _ _ hem] at hcol
      right
      refine ⟨⟨e, he, hcol⟩, fun hcz ↦ hem ?_⟩
      have he_eq : e = e_last :=
        hγ.inj_at_vertex he h_last.inc_right (hcol.trans (hcz ▸ he_last_col.symm))
      exact he_eq ▸ he_last_mem
  · rintro (rfl | ⟨⟨e, he, hcol⟩, hcz⟩)
    · exact ⟨e_last, h_last.inc_right, by rw [swapOnWalk_eq_of_mem _ _ _ he_last_mem, he_last_col]⟩
    · by_cases hem : e ∈ p.edges
      · rcases hp.isKempeWalk.inc_trail_cases ha0 hb0 hp.isTrail hem he with
            ⟨rfl, _⟩ | ⟨_, _, _, _, _, hlast⟩ | ⟨e', he', _, he'v, he'col⟩
        · exact (hne rfl).elim
        · exact (hcz (hcol.symm.trans hlast)).elim
        · refine ⟨e', he'v, ?_⟩
          rw [swapOnWalk_eq_of_mem _ _ _ he', he'col, kempePerm_invol ha0 hb0, hcol]
      · exact ⟨e, he, by rw [swapOnWalk_eq_of_notMem _ _ _ hem, hcol]⟩

/-- Lemma `le:swap` (3) when `v₀ = vₘ`: swapping removes `{b, z}` and inserts `{a, π_{a,b}(z)}`
in `C_γ(v₀)`. -/
theorem swapOnWalk_presentColors_of_eq_ends [Sg.graph.Loopless]
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0) {p : Sg.graph.Walk v₀ v₀}
    (hp : IsMaximalKempeChain Sg γ a b v₀ v₀ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀) :
    presentColors Sg.graph (swapOnWalk γ a b p) v₀ =
      insert a (insert (kempePerm a b (lastColorOfWalk γ 0 p))
        (presentColors Sg.graph γ v₀ \ {b, lastColorOfWalk γ 0 p})) := by
  obtain ⟨v₁, e₁, h₁, q₁, _, he₁_mem, he₁_col⟩ := hp.exists_first_edge
  obtain ⟨w₀, e_last, h_last, q_last, hpeq_last, he_last_mem, he_last_col⟩ := hp.exists_last_edge
  have hmiss : kempePerm a b (lastColorOfWalk γ 0 p) ∈ missingColors Sg.graph k γ v₀ :=
    hp.kempePerm_last_mem_missingColors hγ ha hb ha0 hb0
  ext c
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, mem_presentColors_iff]
  constructor
  · rintro ⟨e, he, hcol⟩
    by_cases hem : e ∈ p.edges
    · rw [swapOnWalk_eq_of_mem _ _ _ hem] at hcol
      by_cases he_last : e = e_last
      · right; left
        exact hcol.symm.trans (congrArg (kempePerm a b) (he_last ▸ he_last_col))
      · rcases hp.isKempeWalk.inc_trail_cases_ne_last ha0 hb0 hp.isTrail hpeq_last hem he he_last
            with ⟨_, _, _, _, _, hfirst⟩ | ⟨e', _, _, _, he'v, he'col⟩
        · left; exact hcol.symm.trans (hfirst ▸ kempePerm_apply_right a b)
        · right; right
          refine ⟨⟨e', he'v, he'col.trans hcol⟩, ?_⟩
          rintro (hcb | hcz)
          · have hce : γ e v₀ = a := by
              have h1 : kempePerm a b (γ e v₀) = b := hcol.trans hcb
              have := congrArg (kempePerm a b) h1
              simpa [kempePerm_invol ha0 hb0] using this
            exact (mem_missingColors_iff.mp ha).2 _ he hce
          · have hce : γ e v₀ = kempePerm a b (lastColorOfWalk γ 0 p) := by
              have h1 : kempePerm a b (γ e v₀) = lastColorOfWalk γ 0 p := hcol.trans hcz
              have := congrArg (kempePerm a b) h1
              simpa [kempePerm_invol ha0 hb0] using this
            exact (mem_missingColors_iff.mp hmiss).2 _ he hce
    · rw [swapOnWalk_eq_of_notMem _ _ _ hem] at hcol
      right; right
      refine ⟨⟨e, he, hcol⟩, ?_⟩
      rintro (hcb | hcz)
      · exact hem (hγ.inj_at_vertex he h₁.inc_left (hcol.trans (hcb ▸ he₁_col.symm)) ▸ he₁_mem)
      · exact hem
          (hγ.inj_at_vertex he h_last.inc_right (hcol.trans (hcz ▸ he_last_col.symm)) ▸ he_last_mem)
  · rintro (rfl | rfl | ⟨⟨e, he, hcol⟩, hne_bz⟩)
    · refine ⟨e₁, h₁.inc_left, ?_⟩
      rw [swapOnWalk_eq_of_mem _ _ _ he₁_mem, he₁_col, kempePerm_apply_right]
    · exact ⟨e_last, h_last.inc_right, by rw [swapOnWalk_eq_of_mem _ _ _ he_last_mem, he_last_col]⟩
    · by_cases hem : e ∈ p.edges
      · have hne_last : e ≠ e_last :=
          fun heq ↦ hne_bz (Or.inr (hcol.symm.trans (heq ▸ he_last_col)))
        rcases hp.isKempeWalk.inc_trail_cases_ne_last ha0 hb0 hp.isTrail hpeq_last hem he hne_last
            with ⟨_, _, _, _, _, hfirst⟩ | ⟨e', he', _, _, he'v, he'col⟩
        · exact (hne_bz (Or.inl (hcol.symm.trans hfirst))).elim
        · refine ⟨e', he'v, ?_⟩
          rw [swapOnWalk_eq_of_mem _ _ _ he', he'col, kempePerm_invol ha0 hb0, hcol]
      · exact ⟨e, he, by rw [swapOnWalk_eq_of_notMem _ _ _ hem, hcol]⟩

/-- For every vertex `v`, any color present at `v` after swapping either was already present at
`v`, or equals `a`, or equals `kempePerm a b (lastColorOfWalk γ 0 p)`. -/
theorem swapOnWalk_presentColors_subset [Sg.graph.Loopless]
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀) (v : α) :
    presentColors Sg.graph (swapOnWalk γ a b p) v ⊆
      insert a (insert (kempePerm a b (lastColorOfWalk γ 0 p)) (presentColors Sg.graph γ v)) := by
  by_cases hvm : v₀ = vₘ
  · subst hvm
    by_cases hv : v = v₀
    · subst hv
      rw [swapOnWalk_presentColors_of_eq_ends hγ ha0 hb0 hp ha hb]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_sdiff] at hc ⊢
      tauto
    · rw [swapOnWalk_presentColors_of_ne hγ ha0 hb0 hp hv hv]
      intro c hc
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
  · by_cases hv0 : v = v₀
    · subst hv0
      rw [swapOnWalk_presentColors_of_ne_ends_start hγ ha0 hb0 hp ha hvm]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_sdiff] at hc ⊢
      tauto
    · by_cases hv1 : v = vₘ
      · subst hv1
        rw [swapOnWalk_presentColors_of_ne_ends_end hγ ha0 hb0 hp ha hb hvm]
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_sdiff] at hc ⊢
        tauto
      · rw [swapOnWalk_presentColors_of_ne hγ ha0 hb0 hp hv0 hv1]
        intro c hc
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)

/-- A missing color `d` at `v` remains missing after swapping on `p` provided `d ≠ a` and
`d ≠ kempePerm a b (lastColorOfWalk γ 0 p)`. -/
theorem swapOnWalk_mem_missingColors_of_ne [Sg.graph.Loopless]
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀)
    {v : α} {d : ℤ} (hd : d ∈ missingColors Sg.graph k γ v)
    (hda : d ≠ a) (hdz : d ≠ kempePerm a b (lastColorOfWalk γ 0 p)) :
    d ∈ missingColors Sg.graph k (swapOnWalk γ a b p) v := by
  have hdk : d ∈ colorSet k := mem_colorSet_of_mem_missingColors hd
  rw [mem_missingColors_iff_notMem_presentColors hdk] at hd ⊢
  intro hmem
  have hsub := swapOnWalk_presentColors_subset hγ ha0 hb0 hp ha hb v hmem
  simp only [Finset.mem_insert, hda, hdz, false_or] at hsub
  exact hd hsub

/-- After swapping on `p`, color `b` is always missing at `v₀` (both when `v₀ ≠ vₘ` and `v₀ = vₘ`).
-/
theorem swapOnWalk_mem_missingColors_start [Sg.graph.Loopless]
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀) :
    b ∈ missingColors Sg.graph k (swapOnWalk γ a b p) v₀ := by
  have hbk : b ∈ colorSet k := presentColors_subset_colorSet hγ v₀ hb
  have hab : a ≠ b := fun h ↦ (mem_missingColors_iff_notMem_presentColors
    (mem_colorSet_of_mem_missingColors ha)).mp ha (h ▸ hb)
  rw [mem_missingColors_iff_notMem_presentColors hbk]
  by_cases hvm : v₀ = vₘ
  · subst hvm
    rw [swapOnWalk_presentColors_of_eq_ends hγ ha0 hb0 hp ha hb]
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, not_or, not_and,
      not_not]
    refine ⟨hab.symm, ?_, by simp⟩
    intro hbz
    have hza : lastColorOfWalk γ 0 p = a := by
      have := congrArg (kempePerm a b) hbz.symm
      simpa [kempePerm_invol ha0 hb0, kempePerm_apply_right] using this
    obtain ⟨_, e_last, h_last, _, _, _, hcol⟩ := hp.exists_last_edge
    exact (mem_missingColors_iff.mp ha).2 _ h_last.inc_right (hcol.trans hza)
  · rw [swapOnWalk_presentColors_of_ne_ends_start hγ ha0 hb0 hp ha hvm]
    simp [hab.symm]

/-- After swapping on `p`, color `a` is always present at `v₀`. -/
theorem swapOnWalk_mem_presentColors_start (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p) :
    a ∈ presentColors Sg.graph (swapOnWalk γ a b p) v₀ := by
  obtain ⟨_, e₁, h₁, _, _, he₁_mem, he₁_col⟩ := hp.exists_first_edge
  exact mem_presentColors_iff.mpr
    ⟨e₁, h₁.inc_left, by rw [swapOnWalk_eq_of_mem _ _ _ he₁_mem, he₁_col, kempePerm_apply_right]⟩

/-- After swapping on `p`, color `lastColorOfWalk γ 0 p` is missing at `vₘ`. -/
theorem swapOnWalk_mem_missingColors_end [Sg.graph.Loopless]
    (hγ : IsSignedEdgeColoring Sg k γ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p)
    (ha : a ∈ missingColors Sg.graph k γ v₀) (hb : b ∈ presentColors Sg.graph γ v₀) :
    lastColorOfWalk γ 0 p ∈ missingColors Sg.graph k (swapOnWalk γ a b p) vₘ := by
  have hzk : lastColorOfWalk γ 0 p ∈ colorSet k := hp.lastColor_mem_colorSet hγ
  have hab : a ≠ b := fun h ↦ (mem_missingColors_iff_notMem_presentColors
    (mem_colorSet_of_mem_missingColors ha)).mp ha (h ▸ hb)
  have hz_ne_pi : lastColorOfWalk γ 0 p ≠ kempePerm a b (lastColorOfWalk γ 0 p) :=
    Ne.symm (kempePerm_ne_self_of_mem hab ha0 hb0 (hp.lastColor_mem_four hγ ha0 hb0))
  rw [mem_missingColors_iff_notMem_presentColors hzk]
  by_cases hvm : v₀ = vₘ
  · subst hvm
    rw [swapOnWalk_presentColors_of_eq_ends hγ ha0 hb0 hp ha hb]
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, not_or, not_and,
      not_not]
    refine ⟨?_, hz_ne_pi, by simp⟩
    intro hza
    obtain ⟨_, e_last, h_last, _, _, _, hcol⟩ := hp.exists_last_edge
    exact (mem_missingColors_iff.mp ha).2 _ h_last.inc_right (hcol.trans hza)
  · rw [swapOnWalk_presentColors_of_ne_ends_end hγ ha0 hb0 hp ha hb hvm]
    simp [hz_ne_pi]

/-- After swapping on `p`, color `kempePerm a b (lastColorOfWalk γ 0 p)` is present at `vₘ`. -/
theorem swapOnWalk_mem_presentColors_end (hp : IsMaximalKempeChain Sg γ a b v₀ vₘ p) :
    kempePerm a b (lastColorOfWalk γ 0 p) ∈ presentColors Sg.graph (swapOnWalk γ a b p) vₘ := by
  obtain ⟨_, e_last, h_last, _, _, he_last_mem, he_last_col⟩ := hp.exists_last_edge
  exact mem_presentColors_iff.mpr
    ⟨e_last, h_last.inc_right, by rw [swapOnWalk_eq_of_mem _ _ _ he_last_mem, he_last_col]⟩

/-- When `b = -a` and `a` is missing at `u`, any two edges in `p.edges` incident with `u` are
equal; in particular, if `e_last ∈ p.edges` is incident with `u`, every edge `e ∈ p.edges`
incident with `u` equals `e_last`. -/
theorem IsKempeWalk.eq_of_inc_of_neg_missing
    (hγ : IsSignedEdgeColoring Sg k γ) {a req : ℤ} {u : α} (ha0 : a ≠ 0)
    (ha : a ∈ missingColors Sg.graph k γ u)
    {x y : α} {p : Sg.graph.Walk x y}
    (hp : IsKempeWalk Sg.graph γ a (-a) p req)
    (hreq : req = a ∨ req = (-a) ∨ req = -a ∨ req = -(-a))
    {e_last : β} (he_last_mem : e_last ∈ p.edges) (he_last_inc : Sg.graph.Inc e_last u)
    {e : β} (he : e ∈ p.edges) (heu : Sg.graph.Inc e u) :
    e = e_last := by
  have hcol_e : γ e u = -a := by
    have h4 := hp.mem_four hγ ha0 (neg_ne_zero.mpr ha0) hreq he heu
    have hne : γ e u ≠ a := (mem_missingColors_iff.mp ha).2 _ heu
    rcases h4 with h | h | h | h
    · exact (hne h).elim
    · exact h
    · exact h
    · exact (hne (by simpa using h)).elim
  have hcol_last : γ e_last u = -a := by
    have h4 := hp.mem_four hγ ha0 (neg_ne_zero.mpr ha0) hreq he_last_mem he_last_inc
    have hne : γ e_last u ≠ a := (mem_missingColors_iff.mp ha).2 _ he_last_inc
    rcases h4 with h | h | h | h
    · exact (hne h).elim
    · exact h
    · exact h
    · exact (hne (by simpa using h)).elim
  exact hγ.inj_at_vertex heu he_last_inc (hcol_e.trans hcol_last.symm)

/-- When `a` is missing at `u` and three edges `e₁, e₂, e₃` incident with `u` carry colors
`b, -a, -b`, every edge of a Kempe walk starting in `{a, b, -a, -b}` that is incident with `u`
must belong to `{e₁, e₂, e₃}`. -/
theorem IsKempeWalk.mem_three_of_inc_of_missing
    (hγ : IsSignedEdgeColoring Sg k γ) {a b req : ℤ} {u : α} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a ∈ missingColors Sg.graph k γ u)
    {x y : α} {p : Sg.graph.Walk x y}
    (hp : IsKempeWalk Sg.graph γ a b p req)
    (hreq : req = a ∨ req = b ∨ req = -a ∨ req = -b)
    {e₁ e₂ e₃ : β} (h₁ : Sg.graph.Inc e₁ u) (h₂ : Sg.graph.Inc e₂ u) (h₃ : Sg.graph.Inc e₃ u)
    (hc₁ : γ e₁ u = b) (hc₂ : γ e₂ u = -a) (hc₃ : γ e₃ u = -b)
    {e : β} (he : e ∈ p.edges) (heu : Sg.graph.Inc e u) :
    e = e₁ ∨ e = e₂ ∨ e = e₃ := by
  have h4 := hp.mem_four hγ ha0 hb0 hreq he heu
  have hne : γ e u ≠ a := (mem_missingColors_iff.mp ha).2 _ heu
  rcases h4 with h | h | h | h
  · exact (hne h).elim
  · left; exact hγ.inj_at_vertex heu h₁ (h.trans hc₁.symm)
  · right; left; exact hγ.inj_at_vertex heu h₂ (h.trans hc₂.symm)
  · right; right; exact hγ.inj_at_vertex heu h₃ (h.trans hc₃.symm)

end SwapPresentColors

end SwapOnWalk

end Papers.arxiv_2609_33108

