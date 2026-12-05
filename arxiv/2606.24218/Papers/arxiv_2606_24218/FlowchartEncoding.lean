module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2606_24218.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base-4 Tape Encoding, Compound `Red-2-LRFC` Operations, and Reversibility

Establishes the base-4 rational tape encoding invariants, compound `Red-2-LRFC` operations
(`M_div`, `M_switch⁻¹`), Case-1 counterexamples and repairs for the missing `M_mult²` scaling
step in `fig/cs-left.pdf` and `fig/cs-right.pdf`, the embedding `Red2LRFC.toTwoLRFC`, scaling
equivariance, and exact step-level reversibility of `TwoLRFC` and `QuadRTM` on standard Lean
axioms.
-/

namespace Papers.arxiv_2606_24218

public section

/-! ## Section 1: Base-4 Rational Tape Encoding Properties -/

private lemma RTMSymbol.val_le_two (s : RTMSymbol) : s.val ≤ 2 := by cases s <;> decide

private lemma RTMSymbol.val_injective : Function.Injective RTMSymbol.val := by
  intro s₁ s₂ h; cases s₁ <;> cases s₂ <;> simp_all

private lemma encodeHalfList_denom_form (l : List RTMSymbol) :
    ∃ (m k : ℕ), m % 3 = 2 ∧ encodeHalfList l = (m : ℚ) / (3 * 4 ^ k) := by
  induction l with
  | nil => exact ⟨2, 0, rfl, by rw [encodeHalfList_nil]; norm_num⟩
  | cons s t ih =>
    rcases ih with ⟨m, k, hm, hEq⟩
    refine ⟨3 * s.val * 4 ^ k + m, k + 1,
      by rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, hm], ?_⟩
    simp only [encodeHalfList_cons, hEq]; push_cast
    have h4 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h4]; ring

/-- Every base-4 half-tape encoding has the exact form `m / (3 * 4^k)` with `m ≡ 2 (mod 3)`. -/
theorem encodeHalf_denom_form (l : Turing.ListBlank RTMSymbol) :
    ∃ (m k : ℕ), m % 3 = 2 ∧ encodeHalf l = (m : ℚ) / (3 * 4 ^ k) := by
  refine Quotient.inductionOn l (fun a => ?_)
  change ∃ (m k : ℕ), m % 3 = 2 ∧ encodeHalf (Turing.ListBlank.mk a) = (m : ℚ) / (3 * 4 ^ k)
  rw [encodeHalf_mk]; exact encodeHalfList_denom_form a

/-- Every base-4 half-tape encoding is strictly positive. -/
theorem encodeHalf_pos (l : Turing.ListBlank RTMSymbol) : 0 < encodeHalf l := by
  rcases encodeHalf_denom_form l with ⟨m, k, hm, hEq⟩; rw [hEq]
  exact div_pos (by exact_mod_cast (by omega : 0 < m)) (by positivity)

private lemma encodeHalfList_le (l : List RTMSymbol) : encodeHalfList l ≤ 2 / 3 := by
  induction l with
  | nil => rw [encodeHalfList_nil]
  | cons s t ih =>
    rw [encodeHalfList_cons]
    have hs : (s.val : ℚ) ≤ 2 := by exact_mod_cast s.val_le_two
    linarith

/-- Every base-4 half-tape encoding is at most `2 / 3`. -/
theorem encodeHalf_le (l : Turing.ListBlank RTMSymbol) : encodeHalf l ≤ 2 / 3 := by
  refine Quotient.inductionOn l (fun a => ?_)
  change encodeHalf (Turing.ListBlank.mk a) ≤ 2 / 3
  rw [encodeHalf_mk]; exact encodeHalfList_le a

private lemma pow_two_mul_encodeHalf_not_int (a : ℕ) (l : Turing.ListBlank RTMSymbol) (n : ℤ) :
    (2 : ℚ) ^ a * encodeHalf l ≠ n := by
  rcases encodeHalf_denom_form l with ⟨m, k, hm, hEq⟩; rw [hEq]; intro h
  have hden : (3 : ℚ) * 4 ^ k ≠ 0 := by positivity
  have hmul : (2 : ℚ) ^ a * (m : ℚ) = (n : ℚ) * (3 * 4 ^ k) := by
    have h1 := congrArg (fun x => x * (3 * 4 ^ k)) h
    rwa [mul_assoc, div_mul_cancel₀ _ hden] at h1
  have hint : ((2 ^ a * m : ℕ) : ℤ) = n * ((3 * 4 ^ k : ℕ) : ℤ) :=
    Rat.intCast_injective (by push_cast; exact hmul)
  have hdvd : 3 ∣ 2 ^ a * m := Int.ofNat_dvd.mp ⟨n * (4 ^ k : ℕ), by rw [hint]; push_cast; ring⟩
  have h3m : 3 ∣ m := ((by decide : Nat.Coprime 3 2).pow_right a).dvd_of_dvd_mul_left hdvd
  omega

/-- No base-4 half-tape encoding is an integer (`05-2LRFC-Completeness.tex:62`). -/
theorem encodeHalf_not_int (l : Turing.ListBlank RTMSymbol) (n : ℤ) : encodeHalf l ≠ n := by
  simpa using pow_two_mul_encodeHalf_not_int 0 l n

/-- Twice a base-4 half-tape encoding is never an integer. -/
theorem two_mul_encodeHalf_not_int (l : Turing.ListBlank RTMSymbol) (n : ℤ) :
    2 * encodeHalf l ≠ n := by
  simpa using pow_two_mul_encodeHalf_not_int 1 l n

/-- Four times a base-4 half-tape encoding is never an integer. -/
theorem four_mul_encodeHalf_not_int (l : Turing.ListBlank RTMSymbol) (n : ℤ) :
    4 * encodeHalf l ≠ n := by
  have h := pow_two_mul_encodeHalf_not_int 2 l n; norm_num at h; exact h

/-- The first coordinate of `encodeTape T` equals `encodeHalf (T.right.cons T.head)`. -/
theorem encodeTape_fst_eq_cons (T : Turing.Tape RTMSymbol) :
    (encodeTape T).1 = encodeHalf (T.right.cons T.head) := by
  rw [encodeTape_fst, encodeHalf_cons]

/-- Reading the leading symbol of a half-tape via floor (`05-2LRFC-Completeness.tex:64-65`). -/
theorem floor_four_mul_encodeHalf (l : Turing.ListBlank RTMSymbol) :
    ⌊4 * encodeHalf l⌋ = (l.head.val : ℤ) := by
  rw [Int.floor_eq_iff, encodeHalf_head_tail l]
  have hpos := encodeHalf_pos l.tail; have hle := encodeHalf_le l.tail
  have h4 : 4 * (((l.head.val : ℚ) + encodeHalf l.tail) / 4) =
      (l.head.val : ℚ) + encodeHalf l.tail := by ring
  rw [h4]; constructor <;> (push_cast; linarith)

/-- Reading the head symbol `s₀` from `(encodeTape T).1` (`05-2LRFC-Completeness.tex:64`). -/
theorem floor_four_mul_encodeTape_fst (T : Turing.Tape RTMSymbol) :
    ⌊4 * (encodeTape T).1⌋ = (T.head.val : ℤ) := by
  rw [encodeTape_fst_eq_cons, floor_four_mul_encodeHalf, Turing.ListBlank.head_cons]

/-- Reading the left-adjacent symbol `s₋₁` from `(encodeTape T).2`
(`05-2LRFC-Completeness.tex:65`). -/
theorem floor_four_mul_encodeTape_snd (T : Turing.Tape RTMSymbol) :
    ⌊4 * (encodeTape T).2⌋ = (T.left.head.val : ℤ) := by
  rw [encodeTape_snd, floor_four_mul_encodeHalf]

/-- `encodeHalf` is injective on `Turing.ListBlank RTMSymbol`. -/
theorem encodeHalf_injective : Function.Injective encodeHalf := by
  have hhead : ∀ {l₁ l₂}, encodeHalf l₁ = encodeHalf l₂ → l₁.head = l₂.head := by
    intro l₁ l₂ h
    have hf : ⌊4 * encodeHalf l₁⌋ = ⌊4 * encodeHalf l₂⌋ := by rw [h]
    rw [floor_four_mul_encodeHalf, floor_four_mul_encodeHalf] at hf
    exact RTMSymbol.val_injective (Int.ofNat.inj hf)
  have hnth : ∀ n (l₁ l₂ : Turing.ListBlank RTMSymbol),
      encodeHalf l₁ = encodeHalf l₂ → l₁.nth n = l₂.nth n := by
    intro n; induction n with
    | zero => intro l₁ l₂ h; simpa using hhead h
    | succ k ih =>
      intro l₁ l₂ h; simp only [Turing.ListBlank.nth_succ]
      apply ih; have h1 := encodeHalf_head_tail l₁; have h2 := encodeHalf_head_tail l₂
      rw [hhead h] at h1; linarith
  exact fun l₁ l₂ h => Turing.ListBlank.ext (fun n => hnth n l₁ l₂ h)

/-- `encodeTape` is injective on `Turing.Tape RTMSymbol`. -/
theorem encodeTape_injective : Function.Injective encodeTape := by
  intro T₁ T₂ h; rcases T₁ with ⟨h₁, l₁, r₁⟩; rcases T₂ with ⟨h₂, l₂, r₂⟩
  have hcons : r₁.cons h₁ = r₂.cons h₂ := encodeHalf_injective (by
    have := congrArg Prod.fst h; rwa [encodeTape_fst_eq_cons, encodeTape_fst_eq_cons] at this)
  have hl : l₁ = l₂ := encodeHalf_injective (by
    have := congrArg Prod.snd h; rwa [encodeTape_snd, encodeTape_snd] at this)
  have hh : h₁ = h₂ := by simpa using congrArg Turing.ListBlank.head hcons
  have hr : r₁ = r₂ := by simpa using congrArg Turing.ListBlank.tail hcons
  subst hh; subst hl; subst hr; rfl

/-- The all-blank tape encodes to `(2 / 3, 2 / 3)` (`05-2LRFC-Completeness.tex:62`). -/
theorem encodeTape_default : encodeTape (default : Turing.Tape RTMSymbol) = (2 / 3, 2 / 3) := by
  ext
  · rw [encodeTape_fst]; change (((RTMSymbol.blank.val : ℚ) + encodeHalf ∅) / 4) = 2 / 3
    simp only [RTMSymbol.val_blank, encodeHalf_empty]; norm_num
  · rw [encodeTape_snd]; exact encodeHalf_empty

/-- Writing symbol `z` at the head updates `y` by `(v(z) - v(s₀)) / 4`
(`05-2LRFC-Completeness.tex:66-69`). -/
theorem encodeTape_write (T : Turing.Tape RTMSymbol) (z : RTMSymbol) :
    encodeTape (T.write z) =
      ((encodeTape T).1 + ((z.val : ℚ) - (T.head.val : ℚ)) / 4, (encodeTape T).2) := by
  rcases T with ⟨h, l, r⟩; ext
  · simp [Turing.Tape.write, encodeTape_fst]; ring
  · simp [Turing.Tape.write, encodeTape_snd]

/-- Moving the head right transforms `(y, θ) ↦ (4y - v(s₀), (θ + v(s₀)) / 4)`
(`05-2LRFC-Completeness.tex:70-74`). -/
theorem encodeTape_move_right (T : Turing.Tape RTMSymbol) :
    encodeTape (T.move Turing.Dir.right) =
      (4 * (encodeTape T).1 - (T.head.val : ℚ), ((encodeTape T).2 + (T.head.val : ℚ)) / 4) := by
  rcases T with ⟨h, l, r⟩; ext
  · rw [encodeTape_fst_eq_cons]; change encodeHalf (r.tail.cons r.head) = _
    rw [Turing.ListBlank.cons_head_tail, encodeTape_fst]; ring
  · rw [encodeTape_snd]; change encodeHalf (l.cons h) = _
    rw [encodeHalf_cons, encodeTape_snd]; ring

/-- Moving the head left transforms `(y, θ) ↦ ((y + v(s₋₁)) / 4, 4θ - v(s₋₁))`
(`05-2LRFC-Completeness.tex:75-79`). -/
theorem encodeTape_move_left (T : Turing.Tape RTMSymbol) :
    encodeTape (T.move Turing.Dir.left) =
      (((encodeTape T).1 + (T.left.head.val : ℚ)) / 4,
        4 * (encodeTape T).2 - (T.left.head.val : ℚ)) := by
  rcases T with ⟨h, l, r⟩; ext
  · rw [encodeTape_fst_eq_cons]; change encodeHalf ((r.cons h).cons l.head) = _
    rw [encodeHalf_cons, ← encodeTape_fst_eq_cons ⟨h, l, r⟩]; ring
  · rw [encodeTape_snd]; change encodeHalf l.tail = _
    rw [encodeTape_snd, encodeHalf_head_tail l]; ring

/-! ## Section 2: Compound `Red-2-LRFC` Operations & Case-1 Head-Movement Repair -/

/-- Apply a list of `RedOp` primitive steps left-to-right at unit scale `ε = 1`. -/
def applyRedOps (ops : List RedOp) (p : ℚ × ℚ) : ℚ × ℚ :=
  ops.foldl (fun acc op => op.applyScaled 1 acc) p

@[simp] lemma applyRedOps_nil (p : ℚ × ℚ) : applyRedOps [] p = p := by rfl

@[simp] lemma applyRedOps_cons (op : RedOp) (ops : List RedOp) (p : ℚ × ℚ) :
    applyRedOps (op :: ops) p = applyRedOps ops (op.applyScaled 1 p) := by rfl

lemma applyRedOps_append (ops₁ ops₂ : List RedOp) (p : ℚ × ℚ) :
    applyRedOps (ops₁ ++ ops₂) p = applyRedOps ops₂ (applyRedOps ops₁ p) := by
  induction ops₁ generalizing p with | nil => rfl | cons _ _ ih => exact ih _

/-- The 5-step sequence realizing `M_div = M_switch · M_mult · M_switch³ = diag(1/2, 2)`
(`05-2LRFC-Completeness.tex:89-96`). -/
def divRedOps : List RedOp := [.switch, .switch, .switch, .mult, .switch]

/-- The 3-step sequence realizing `M_switch⁻¹ = M_switch³` (`05-2LRFC-Completeness.tex:103-107`). -/
def switchInvRedOps : List RedOp := [.switch, .switch, .switch]

/-- `divRedOps` maps `(y, θ) ↦ (y / 2, 2θ)`. -/
theorem applyRedOps_div (p : ℚ × ℚ) : applyRedOps divRedOps p = (p.1 / 2, 2 * p.2) := by
  rcases p with ⟨y, θ⟩; ext <;> simp [divRedOps, applyRedOps]

/-- `switchInvRedOps` maps `(y, θ) ↦ (-θ, y)`. -/
theorem applyRedOps_switchInv (p : ℚ × ℚ) : applyRedOps switchInvRedOps p = (-p.2, p.1) := by
  rcases p with ⟨y, θ⟩; ext <;> simp [switchInvRedOps, applyRedOps]

/-- Primitive `RedOp` sequence along branch `s` of the read tree. -/
def readBranchOps : RTMSymbol → List RedOp
  | .blank => [.mult, .shiftDown, .mult] | .one => [.mult, .mult, .shiftDown]
  | .zero => [.mult, .mult]

/-- Primitive `RedOp` sequence along branch `s` of the write tree. -/
def writeBranchOps : RTMSymbol → List RedOp
  | .blank => divRedOps ++ [.shiftUp] ++ divRedOps
  | .one => [.shiftUp] ++ divRedOps ++ divRedOps | .zero => divRedOps ++ divRedOps

lemma applyRedOps_readBranch (s : RTMSymbol) (p : ℚ × ℚ) :
    applyRedOps (readBranchOps s) p = (4 * p.1 - (s.val : ℚ), p.2 / 4) := by
  rcases p with ⟨y, θ⟩; cases s <;> (ext <;> simp [readBranchOps, applyRedOps] <;> ring)

lemma applyRedOps_writeBranch (s : RTMSymbol) (p : ℚ × ℚ) :
    applyRedOps (writeBranchOps s) p = ((p.1 + (s.val : ℚ)) / 4, 4 * p.2) := by
  rcases p with ⟨y, θ⟩
  cases s <;> simp only [writeBranchOps, applyRedOps_append, applyRedOps_div, applyRedOps_cons,
    applyRedOps_nil, RedOp.applyScaled_shiftUp, RTMSymbol.val_blank, RTMSymbol.val_one,
    RTMSymbol.val_zero] <;> (ext <;> ring)

/-- Node sequence drawn in `fig/cs-left.pdf` along branch `s` (without `M_mult²`). -/
def figLeftUnrepairedOps (s : RTMSymbol) : List RedOp :=
  [.switch] ++ readBranchOps s ++ switchInvRedOps ++ writeBranchOps s

/-- Node sequence drawn in `fig/cs-right.pdf` along branch `s` (without `M_mult²`). -/
def figRightUnrepairedOps (s : RTMSymbol) : List RedOp :=
  readBranchOps s ++ [.switch] ++ writeBranchOps s ++ switchInvRedOps

/-- Case-1 diagram counterexample (`fig/cs-left.pdf`): on the blank tape `(2/3, 2/3)`,
tracing `fig/cs-left.pdf` without `M_mult²` yields `(13/24, 8/3) ≠ (2/3, 2/3)`. -/
theorem counterexample_fig_left_without_mult2 :
    let T : Turing.Tape RTMSymbol := default
    applyRedOps (figLeftUnrepairedOps T.left.head) (encodeTape T) = (13 / 24, 8 / 3) ∧
      applyRedOps (figLeftUnrepairedOps T.left.head) (encodeTape T) ≠
        encodeTape (T.move Turing.Dir.left) := by
  dsimp only
  have hT : (default : Turing.Tape RTMSymbol).left.head = .blank := rfl
  have hmv : encodeTape ((default : Turing.Tape RTMSymbol).move Turing.Dir.left) =
      (2 / 3, 2 / 3) := by
    rw [encodeTape_move_left, encodeTape_default, hT]; ext <;> norm_num
  have hcalc : applyRedOps (figLeftUnrepairedOps .blank) (2 / 3, 2 / 3) = (13 / 24, 8 / 3) := by
    simp only [figLeftUnrepairedOps, applyRedOps_append, applyRedOps_cons, applyRedOps_nil,
      applyRedOps_readBranch, applyRedOps_switchInv, applyRedOps_writeBranch,
      RedOp.applyScaled_switch, RTMSymbol.val_blank]
    ext <;> norm_num
  rw [hT, encodeTape_default, hmv, hcalc]
  exact ⟨rfl, fun h => by have h1 := congrArg Prod.fst h; norm_num at h1⟩

/-- Case-1 diagram counterexample (`fig/cs-right.pdf`): on the blank tape `(2/3, 2/3)`,
tracing `fig/cs-right.pdf` without `M_mult²` yields `(8/3, 13/24) ≠ (2/3, 2/3)`. -/
theorem counterexample_fig_right_without_mult2 :
    let T : Turing.Tape RTMSymbol := default
    applyRedOps (figRightUnrepairedOps T.head) (encodeTape T) = (8 / 3, 13 / 24) ∧
      applyRedOps (figRightUnrepairedOps T.head) (encodeTape T) ≠
        encodeTape (T.move Turing.Dir.right) := by
  dsimp only
  have hT : (default : Turing.Tape RTMSymbol).head = .blank := rfl
  have hmv : encodeTape ((default : Turing.Tape RTMSymbol).move Turing.Dir.right) =
      (2 / 3, 2 / 3) := by
    rw [encodeTape_move_right, encodeTape_default, hT]; ext <;> norm_num
  have hcalc : applyRedOps (figRightUnrepairedOps .blank) (2 / 3, 2 / 3) = (8 / 3, 13 / 24) := by
    simp only [figRightUnrepairedOps, applyRedOps_append, applyRedOps_cons, applyRedOps_nil,
      applyRedOps_readBranch, applyRedOps_switchInv, applyRedOps_writeBranch,
      RedOp.applyScaled_switch, RTMSymbol.val_blank]
    ext <;> norm_num
  rw [hT, encodeTape_default, hmv, hcalc]
  exact ⟨rfl, fun h => by have h1 := congrArg Prod.fst h; norm_num at h1⟩

/-- Repaired left head-movement branch sequence: inserts `M_mult²` after `Switch⁻¹`. -/
def repairedMoveLeftOps (s : RTMSymbol) : List RedOp :=
  [.switch] ++ readBranchOps s ++ switchInvRedOps ++ [.mult, .mult] ++ writeBranchOps s

/-- Repaired right head-movement branch sequence: inserts `M_mult²` after `Switch`. -/
def repairedMoveRightOps (s : RTMSymbol) : List RedOp :=
  readBranchOps s ++ [.switch, .mult, .mult] ++ writeBranchOps s ++ switchInvRedOps

/-- The repaired left-move sequence computes the exact left-shift tape transformation. -/
theorem applyRedOps_repairedMoveLeft (T : Turing.Tape RTMSymbol) :
    applyRedOps (repairedMoveLeftOps T.left.head) (encodeTape T) =
      encodeTape (T.move Turing.Dir.left) := by
  rw [encodeTape_move_left]
  simp only [repairedMoveLeftOps, applyRedOps_append, applyRedOps_cons, applyRedOps_nil,
    applyRedOps_readBranch, applyRedOps_switchInv, applyRedOps_writeBranch,
    RedOp.applyScaled_switch, RedOp.applyScaled_mult]
  ext <;> ring

/-- The repaired right-move sequence computes the exact right-shift tape transformation. -/
theorem applyRedOps_repairedMoveRight (T : Turing.Tape RTMSymbol) :
    applyRedOps (repairedMoveRightOps T.head) (encodeTape T) =
      encodeTape (T.move Turing.Dir.right) := by
  rw [encodeTape_move_right]
  simp only [repairedMoveRightOps, applyRedOps_append, applyRedOps_cons, applyRedOps_nil,
    applyRedOps_readBranch, applyRedOps_switchInv, applyRedOps_writeBranch,
    RedOp.applyScaled_switch, RedOp.applyScaled_mult]
  ext <;> ring

/-! ## Section 3: `Red2LRFC → TwoLRFC`, Scaling Equivariance, and Reversibility -/

private lemma port_halt_eq {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (v : V) (hk : F.kind v = .halt) (i : (F.kind v).InIdx) :
    (⟨v, i⟩ : FlowInPort F.kind) = F.haltInPort := by
  have hv : v = F.halt := F.unique_halt v hk; subst hv; rw [RevFlowchart.haltInPort_eq]
  refine Sigma.ext rfl (heq_of_eq ?_)
  have haux : ∀ (k : FlowNodeKind Op Cond) (_ : k = .halt) (a b : k.InIdx), a = b := by
    rintro _ rfl a b; cases a; cases b; rfl
  exact haux (F.kind F.halt) hk i _

private lemma cast_inIdx_eq {Op Cond : Type*} {k : FlowNodeKind Op Cond} {c : Cond}
    (hk : k = .assert c) (i : k.InIdx) :
    i = cast (by rw [hk]; rfl) (cast (by rw [hk]; rfl) i : Bool) := by subst hk; rfl

private lemma cast_outIdx_eq {Op Cond : Type*} {k : FlowNodeKind Op Cond} {c : Cond}
    (hk : k = .test c) (o : k.OutIdx) :
    o = cast (by rw [hk]; rfl) (cast (by rw [hk]; rfl) o : Bool) := by subst hk; rfl

private def boolNotEquiv : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩

private def toTwoKind : FlowNodeKind RedOp Unit → FlowNodeKind AffineOp2 LinearCond2
  | .start => .start | .halt => .halt | .step op => .step (op.toAffineOp2 1)
  | .test () => .test ⟨-1, 0, -1⟩ | .assert () => .assert ⟨-1, 0, -1⟩

private def toTwoInIdx : (k : FlowNodeKind RedOp Unit) → k.InIdx ≃ (toTwoKind k).InIdx
  | .assert () => boolNotEquiv | .start => Equiv.refl _ | .halt => Equiv.refl _
  | .step _ => Equiv.refl _ | .test () => Equiv.refl _

private def toTwoOutIdx : (k : FlowNodeKind RedOp Unit) → k.OutIdx ≃ (toTwoKind k).OutIdx
  | .test () => boolNotEquiv | .start => Equiv.refl _ | .halt => Equiv.refl _
  | .step _ => Equiv.refl _ | .assert () => Equiv.refl _

/-- Embed a `Red2LRFC` into a general `TwoLRFC` (Definition 3, `04-TuringCompleteSystem.tex:68-79`)
using linear condition `-y ≤ -1` (i.e. `1 ≤ y`) with swapped Boolean ports on tests/assertions. -/
def Red2LRFC.toTwoLRFC {V : Type*} (F : Red2LRFC V) : TwoLRFC V where
  kind v := toTwoKind (F.kind v)
  start := F.start
  halt := F.halt
  kind_start := by rw [F.kind_start]; rfl
  kind_halt := by rw [F.kind_halt]; rfl
  unique_start v hv := F.unique_start v (by cases h : F.kind v <;> simp_all [toTwoKind])
  unique_halt v hv := F.unique_halt v (by cases h : F.kind v <;> simp_all [toTwoKind])
  wire :=
    ((Equiv.sigmaCongrRight fun v => toTwoOutIdx (F.kind v)).symm.trans F.wire).trans
      (Equiv.sigmaCongrRight fun v => toTwoInIdx (F.kind v))

private def toTwoInEquiv {V : Type*} (F : Red2LRFC V) :
    FlowInPort F.kind ≃ FlowInPort F.toTwoLRFC.kind :=
  Equiv.sigmaCongrRight (fun v => toTwoInIdx (F.kind v))

private def toTwoOutEquiv {V : Type*} (F : Red2LRFC V) :
    FlowOutPort F.kind ≃ FlowOutPort F.toTwoLRFC.kind :=
  Equiv.sigmaCongrRight (fun v => toTwoOutIdx (F.kind v))

private lemma linearCond_neg_one_eval (p : ℚ × ℚ) :
    (⟨-1, 0, -1⟩ : LinearCond2).eval p = !decide (p.1 < 1) := by
  rw [LinearCond2.eval_eq_decide]
  by_cases h : p.1 < 1
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private lemma toTwoLRFC_startOutPort {V : Type*} (F : Red2LRFC V) :
    toTwoOutEquiv F F.startOutPort = F.toTwoLRFC.startOutPort := by
  rw [RevFlowchart.startOutPort_eq, RevFlowchart.startOutPort_eq]
  have haux : ∀ (k : FlowNodeKind RedOp Unit) (hk : k = .start),
      toTwoOutIdx k (cast (by rw [hk]; rfl) ()) =
        cast (by rw [show toTwoKind k = .start by rw [hk]; rfl]; rfl) () := by rintro _ rfl; rfl
  exact Sigma.ext rfl (heq_of_eq (haux (F.kind F.start) F.kind_start))

private lemma toTwoLRFC_haltInPort {V : Type*} (F : Red2LRFC V) :
    toTwoInEquiv F F.haltInPort = F.toTwoLRFC.haltInPort := by
  rw [RevFlowchart.haltInPort_eq, RevFlowchart.haltInPort_eq]
  have haux : ∀ (k : FlowNodeKind RedOp Unit) (hk : k = .halt),
      toTwoInIdx k (cast (by rw [hk]; rfl) ()) =
        cast (by rw [show toTwoKind k = .halt by rw [hk]; rfl]; rfl) () := by rintro _ rfl; rfl
  exact Sigma.ext rfl (heq_of_eq (haux (F.kind F.halt) F.kind_halt))

private lemma toTwoLRFC_step {V : Type*} (F : Red2LRFC V) (cfg : FlowConfig F) :
    F.toTwoLRFC.step (toTwoInEquiv F cfg.1, cfg.2) =
      (F.stepScaled 1 cfg).map (fun c => (toTwoInEquiv F c.1, c.2)) := by
  rcases cfg with ⟨⟨v, inp⟩, p⟩; rw [TwoLRFC.step_eq, Red2LRFC.stepScaled_eq]
  cases hk : F.kind v with
  | start => exact Empty.elim (cast (by rw [hk]; rfl) inp)
  | halt =>
    rw [port_halt_eq F v hk inp, toTwoLRFC_haltInPort, RevFlowchart.step_halt,
      RevFlowchart.step_halt]; rfl
  | step op =>
    have hk2 : toTwoKind (F.kind v) = .step (op.toAffineOp2 1) := by rw [hk]; rfl
    have hL := RevFlowchart.step_step F.toTwoLRFC AffineOp2.apply LinearCond2.eval v _ hk2
      (toTwoInIdx (F.kind v) inp) p
    have hR := RevFlowchart.step_step F (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1))
      v op hk inp p
    change RevFlowchart.step F.toTwoLRFC AffineOp2.apply LinearCond2.eval
      (⟨v, (toTwoInIdx (F.kind v) inp : (F.toTwoLRFC.kind v).InIdx)⟩, p) = _
    rw [hL, hR]; simp only [Option.map_some, RedOp.toAffineOp2_apply]
    refine congrArg some (Prod.ext ?_ rfl)
    change toTwoInEquiv F (F.wire ((toTwoOutEquiv F).symm _)) = toTwoInEquiv F (F.wire _)
    congr 2; apply (toTwoOutEquiv F).injective; rw [Equiv.apply_symm_apply]
    have haux : ∀ (k : FlowNodeKind RedOp Unit) (h : k = .step op),
        toTwoOutIdx k (cast (by rw [h]; rfl) ()) =
          cast (by rw [show toTwoKind k = .step (op.toAffineOp2 1) by rw [h]; rfl]; rfl) () := by
      rintro _ rfl; rfl
    exact Sigma.ext rfl (heq_of_eq (haux (F.kind v) hk).symm)
  | test u =>
    cases u
    have hk2 : toTwoKind (F.kind v) = .test ⟨-1, 0, -1⟩ := by rw [hk]; rfl
    have hL := RevFlowchart.step_test F.toTwoLRFC AffineOp2.apply LinearCond2.eval v _ hk2
      (toTwoInIdx (F.kind v) inp) p
    have hR := RevFlowchart.step_test F (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1))
      v () hk inp p
    change RevFlowchart.step F.toTwoLRFC AffineOp2.apply LinearCond2.eval
      (⟨v, (toTwoInIdx (F.kind v) inp : (F.toTwoLRFC.kind v).InIdx)⟩, p) = _
    rw [hL, hR]; simp only [Option.map_some, linearCond_neg_one_eval]
    refine congrArg some (Prod.ext ?_ rfl)
    change toTwoInEquiv F (F.wire ((toTwoOutEquiv F).symm _)) = toTwoInEquiv F (F.wire _)
    congr 2; apply (toTwoOutEquiv F).injective; rw [Equiv.apply_symm_apply]
    have haux : ∀ (k : FlowNodeKind RedOp Unit) (h : k = .test ()) (b : Bool),
        toTwoOutIdx k (cast (by rw [h]; rfl) b) =
          cast (by rw [show toTwoKind k = .test ⟨-1, 0, -1⟩ by rw [h]; rfl]; rfl) (!b) := by
      rintro _ rfl _; rfl
    exact Sigma.ext rfl (heq_of_eq (haux (F.kind v) hk _).symm)
  | assert u =>
    cases u
    have hk2 : toTwoKind (F.kind v) = .assert ⟨-1, 0, -1⟩ := by rw [hk]; rfl
    set b : Bool := cast (by rw [hk]; rfl) inp
    have hinp : inp = cast (by rw [hk]; rfl) b := cast_inIdx_eq hk inp
    have hinp2 : (toTwoInIdx (F.kind v) inp : (toTwoKind (F.kind v)).InIdx) =
        cast (by rw [hk2]; rfl) (!b) := by
      rw [hinp]
      have haux : ∀ (k : FlowNodeKind RedOp Unit) (h : k = .assert ()) (b' : Bool),
          toTwoInIdx k (cast (by rw [h]; rfl) b') =
            cast (by rw [show toTwoKind k = .assert ⟨-1, 0, -1⟩ by rw [h]; rfl]; rfl) (!b') := by
        rintro _ rfl _; rfl
      exact haux (F.kind v) hk b
    have hL := RevFlowchart.step_assert F.toTwoLRFC AffineOp2.apply LinearCond2.eval v _ hk2 (!b) p
    have hR := RevFlowchart.step_assert F (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1))
      v () hk b p
    change RevFlowchart.step F.toTwoLRFC AffineOp2.apply LinearCond2.eval
      (⟨v, (toTwoInIdx (F.kind v) inp : (toTwoKind (F.kind v)).InIdx)⟩, p) = _
    rw [hinp2, hinp]
    refine hL.trans (Eq.trans ?_ (congrArg (Option.map _) hR.symm))
    rw [linearCond_neg_one_eval]
    by_cases hcond : decide (p.1 < 1) = b
    · simp only [hcond, ↓reduceIte, Option.map_some]
      refine congrArg some (Prod.ext ?_ rfl)
      change toTwoInEquiv F (F.wire ((toTwoOutEquiv F).symm _)) = toTwoInEquiv F (F.wire _)
      congr 2; apply (toTwoOutEquiv F).injective; rw [Equiv.apply_symm_apply]
      have haux : ∀ (k : FlowNodeKind RedOp Unit) (h : k = .assert ()),
          toTwoOutIdx k (cast (by rw [h]; rfl) ()) =
            cast (by rw [show toTwoKind k = .assert ⟨-1, 0, -1⟩ by rw [h]; rfl]; rfl) () := by
        rintro _ rfl; rfl
      exact Sigma.ext rfl (heq_of_eq (haux (F.kind v) hk).symm)
    · have hcond' : ¬((!decide (p.1 < 1)) = !b) := fun h => hcond (Bool.not_inj h)
      simp [hcond, hcond']

private lemma toTwoLRFC_evalSteps {V : Type*} (F : Red2LRFC V) (n : ℕ) (cfg : FlowConfig F) :
    F.toTwoLRFC.evalSteps AffineOp2.apply LinearCond2.eval n (toTwoInEquiv F cfg.1, cfg.2) =
      (F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n cfg).map
        (fun c => (toTwoInEquiv F c.1, c.2)) := by
  induction n with
  | zero => simp [RevFlowchart.evalSteps_zero]
  | succ k ih =>
    simp only [RevFlowchart.evalSteps_succ, ih]
    cases F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) k cfg with
    | none => rfl
    | some c =>
      have hst := toTwoLRFC_step F c
      rw [TwoLRFC.step_eq, Red2LRFC.stepScaled_eq] at hst; exact hst

/-- `F.toTwoLRFC` preserves halting with exact output `(y, θ)` for every `Red2LRFC`. -/
theorem Red2LRFC.toTwoLRFC_haltsWith_iff {V : Type*} (F : Red2LRFC V) (p₀ p₁ : ℚ × ℚ) :
    F.toTwoLRFC.HaltsWith p₀ p₁ ↔ F.HaltsWith p₀ p₁ := by
  rw [TwoLRFC.haltsWith_iff, Red2LRFC.haltsWith_iff, Red2LRFC.haltsWithScaled_iff,
    RevFlowchart.haltsWith_iff, RevFlowchart.haltsWith_iff]
  have hinit : F.toTwoLRFC.initConfig p₀ =
      (toTwoInEquiv F (F.initConfig p₀).1, (F.initConfig p₀).2) := by
    rw [RevFlowchart.initConfig_eq, RevFlowchart.initConfig_eq]; refine Prod.ext ?_ rfl
    change toTwoInEquiv F (F.wire ((toTwoOutEquiv F).symm F.toTwoLRFC.startOutPort)) =
      toTwoInEquiv F (F.wire F.startOutPort)
    rw [← toTwoLRFC_startOutPort F, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨n, hn⟩; rw [hinit, toTwoLRFC_evalSteps] at hn
    cases h : F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
        (F.initConfig p₀) with
    | none => simp [h] at hn
    | some c =>
      rw [h] at hn; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨hport, rfl⟩; rw [← toTwoLRFC_haltInPort F] at hport
      exact ⟨n, by rw [h]; exact congrArg some (Prod.ext ((toTwoInEquiv F).injective hport) rfl)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hinit, toTwoLRFC_evalSteps, hn]; simp [toTwoLRFC_haltInPort]⟩

private def scalePair (ε : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (ε * p.1, ε * p.2)

private lemma redOp_applyScaled_scalePair (ε : ℚ) (op : RedOp) (p : ℚ × ℚ) :
    op.applyScaled ε (scalePair ε p) = scalePair ε (op.applyScaled 1 p) := by
  cases op <;> rcases p with ⟨y, θ⟩ <;> ext <;>
    simp [scalePair, RedOp.applyScaled_shiftUp, RedOp.applyScaled_shiftDown,
      RedOp.applyScaled_mult, RedOp.applyScaled_switch] <;> ring

private lemma decide_scalePair_lt {ε : ℚ} (hε : 0 < ε) (p : ℚ × ℚ) :
    decide ((scalePair ε p).1 < ε) = decide (p.1 < 1) := by
  simp only [scalePair]; exact decide_eq_decide.mpr ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private lemma red2LRFC_stepScaled_scalePair {V : Type*} (F : Red2LRFC V) {ε : ℚ} (hε : 0 < ε)
    (cfg : FlowConfig F) :
    F.stepScaled ε (cfg.1, scalePair ε cfg.2) =
      (F.stepScaled 1 cfg).map (fun c => (c.1, scalePair ε c.2)) := by
  rcases cfg with ⟨⟨v, inp⟩, p⟩; rw [Red2LRFC.stepScaled_eq, Red2LRFC.stepScaled_eq]
  cases hk : F.kind v with
  | start => exact Empty.elim (cast (by rw [hk]; rfl) inp)
  | halt => rw [port_halt_eq F v hk inp, RevFlowchart.step_halt, RevFlowchart.step_halt]; rfl
  | step op =>
    rw [RevFlowchart.step_step F _ _ v op hk, RevFlowchart.step_step F _ _ v op hk]
    simp [redOp_applyScaled_scalePair]
  | test u =>
    cases u; rw [RevFlowchart.step_test F _ _ v () hk, RevFlowchart.step_test F _ _ v () hk]
    simp [decide_scalePair_lt hε]
  | assert u =>
    cases u; set b : Bool := cast (by rw [hk]; rfl) inp
    rw [cast_inIdx_eq hk inp, RevFlowchart.step_assert F _ _ v () hk b,
      RevFlowchart.step_assert F _ _ v () hk b, decide_scalePair_lt hε]
    split_ifs <;> rfl

private lemma red2LRFC_evalSteps_scalePair {V : Type*} (F : Red2LRFC V) {ε : ℚ} (hε : 0 < ε)
    (n : ℕ) (cfg : FlowConfig F) :
    F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n (cfg.1, scalePair ε cfg.2) =
      (F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n cfg).map
        (fun c => (c.1, scalePair ε c.2)) := by
  induction n with
  | zero => simp [RevFlowchart.evalSteps_zero]
  | succ k ih =>
    simp only [RevFlowchart.evalSteps_succ, ih]
    cases F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) k cfg with
    | none => rfl
    | some c =>
      have hst := red2LRFC_stepScaled_scalePair F hε c
      rw [Red2LRFC.stepScaled_eq, Red2LRFC.stepScaled_eq] at hst; exact hst

/-- Scaling equivariance of `Red2LRFC` (`062-LensScape.tex:62-67`): scaling thresholds and shifts
by any `ε > 0` commutes identically with scaling `(y, θ) ↦ (εy, εθ)`. -/
theorem Red2LRFC.haltsWithScaled_mul_iff {V : Type*} (F : Red2LRFC V) {ε : ℚ} (hε : 0 < ε)
    (p₀ p₁ : ℚ × ℚ) :
    F.HaltsWithScaled ε (ε * p₀.1, ε * p₀.2) (ε * p₁.1, ε * p₁.2) ↔ F.HaltsWith p₀ p₁ := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  rw [Red2LRFC.haltsWithScaled_iff, Red2LRFC.haltsWith_iff, Red2LRFC.haltsWithScaled_iff,
    RevFlowchart.haltsWith_iff, RevFlowchart.haltsWith_iff]
  have hinit : F.initConfig (ε * p₀.1, ε * p₀.2) =
      ((F.initConfig p₀).1, scalePair ε (F.initConfig p₀).2) := by
    rw [RevFlowchart.initConfig_eq, RevFlowchart.initConfig_eq]; rfl
  constructor
  · rintro ⟨n, hn⟩; rw [hinit, red2LRFC_evalSteps_scalePair F hε] at hn
    cases h : F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
        (F.initConfig p₀) with
    | none => simp [h] at hn
    | some c =>
      rw [h] at hn; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨hc1, hc2⟩
      exact ⟨n, by rw [h]; exact congrArg some (Prod.ext hc1 (Prod.ext
        (mul_left_cancel₀ hε0 (congrArg Prod.fst hc2))
        (mul_left_cancel₀ hε0 (congrArg Prod.snd hc2))))⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hinit, red2LRFC_evalSteps_scalePair F hε, hn]; rfl⟩

private def revNodeKind : FlowNodeKind AffineOp2 LinearCond2 → FlowNodeKind AffineOp2 LinearCond2
  | .start => .halt | .halt => .start | .step op => .step op.inv
  | .test c => .assert c | .assert c => .test c

private def revOutToIn : (k : FlowNodeKind AffineOp2 LinearCond2) → k.OutIdx ≃ (revNodeKind k).InIdx
  | .start => Equiv.refl _ | .halt => Equiv.refl _ | .step _ => Equiv.refl _
  | .test _ => Equiv.refl _ | .assert _ => Equiv.refl _

private def revInToOut : (k : FlowNodeKind AffineOp2 LinearCond2) → k.InIdx ≃ (revNodeKind k).OutIdx
  | .start => Equiv.refl _ | .halt => Equiv.refl _ | .step _ => Equiv.refl _
  | .test _ => Equiv.refl _ | .assert _ => Equiv.refl _

/-- Reverse a `TwoLRFC` by swapping `start ↔ halt`, `test ↔ assert`, `step op ↔ step op.inv`,
and inverting all directed wires (`04-TuringCompleteSystem.tex:30-35`). -/
def TwoLRFC.reverse {V : Type*} (F : TwoLRFC V) : TwoLRFC V where
  kind v := revNodeKind (F.kind v)
  start := F.halt
  halt := F.start
  kind_start := by rw [F.kind_halt]; rfl
  kind_halt := by rw [F.kind_start]; rfl
  unique_start v hv := F.unique_halt v (by cases h : F.kind v <;> simp_all [revNodeKind])
  unique_halt v hv := F.unique_start v (by cases h : F.kind v <;> simp_all [revNodeKind])
  wire :=
    ((Equiv.sigmaCongrRight (fun v => revInToOut (F.kind v))).symm.trans F.wire.symm).trans
      (Equiv.sigmaCongrRight (fun v => revOutToIn (F.kind v)))

/-- Map an output port of `F` to the corresponding input port of `F.reverse`. -/
def TwoLRFC.toReverseInPort {V : Type*} (F : TwoLRFC V) :
    FlowOutPort F.kind ≃ FlowInPort F.reverse.kind :=
  Equiv.sigmaCongrRight (fun v => revOutToIn (F.kind v))

private def revOutEquiv {V : Type*} (F : TwoLRFC V) :
    FlowInPort F.kind ≃ FlowOutPort F.reverse.kind :=
  Equiv.sigmaCongrRight (fun v => revInToOut (F.kind v))

private lemma twoLRFC_step_fwd_reverse {V : Type*} (F : TwoLRFC V)
    (port₁ port₂ : FlowInPort F.kind) (p₁ p₂ : ℚ × ℚ)
    (h : F.step (port₁, p₁) = some (port₂, p₂)) :
    F.reverse.step (F.toReverseInPort (F.wire.symm port₂), p₂) =
      some (F.toReverseInPort (F.wire.symm port₁), p₁) := by
  rcases port₁ with ⟨v, i⟩; rw [TwoLRFC.step_eq] at h; rw [TwoLRFC.step_eq]
  cases hk : F.kind v with
  | start => exact Empty.elim (cast (by rw [hk]; rfl) i)
  | halt => rw [port_halt_eq F v hk i, RevFlowchart.step_halt] at h; cases h
  | step op =>
    rw [RevFlowchart.step_step F _ _ v op hk] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; rw [Equiv.symm_apply_apply]
    have hkR : revNodeKind (F.kind v) = .step op.inv := by rw [hk]; rfl
    have hR := RevFlowchart.step_step F.reverse AffineOp2.apply LinearCond2.eval v op.inv hkR
      (revOutToIn (F.kind v) (cast (by rw [hk]; rfl) ())) (op.apply p₁)
    change RevFlowchart.step F.reverse AffineOp2.apply LinearCond2.eval
      (⟨v, (revOutToIn (F.kind v) (cast (by rw [hk]; rfl) ()) : (revNodeKind (F.kind v)).InIdx)⟩,
        _) = _
    rw [hR]; simp only [AffineOp2.inv_apply]; refine congrArg some (Prod.ext ?_ rfl)
    change F.toReverseInPort (F.wire.symm ((revOutEquiv F).symm _)) = _
    congr 2; apply (revOutEquiv F).injective; rw [Equiv.apply_symm_apply]
    have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .step op) (x : k.InIdx),
        revInToOut k x = cast (by rw [show revNodeKind k =
          .step op.inv by rw [h']; rfl]; rfl) () := by
      rintro _ rfl x; cases x; rfl
    exact Sigma.ext rfl (heq_of_eq (haux (F.kind v) hk i).symm)
  | test cond =>
    rw [RevFlowchart.step_test F _ _ v cond hk] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; rw [Equiv.symm_apply_apply]
    have hkR : revNodeKind (F.kind v) = .assert cond := by rw [hk]; rfl
    have hcast : (revOutToIn (F.kind v) (cast (by rw [hk]; rfl) (cond.eval p₁)) :
        (revNodeKind (F.kind v)).InIdx) = cast (by rw [hkR]; rfl) (cond.eval p₁) := by
      have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .test cond) (b : Bool),
          revOutToIn k (cast (by rw [h']; rfl) b) =
            cast (by rw [show revNodeKind k = .assert cond by rw [h']; rfl]; rfl) b := by
        rintro _ rfl _; rfl
      exact haux (F.kind v) hk _
    have hR := RevFlowchart.step_assert F.reverse AffineOp2.apply LinearCond2.eval v cond hkR
      (cond.eval p₁) p₁
    change RevFlowchart.step F.reverse AffineOp2.apply LinearCond2.eval
      (⟨v, (revOutToIn (F.kind v) _ : (revNodeKind (F.kind v)).InIdx)⟩, p₁) = _
    rw [hcast]
    refine hR.trans ?_
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    refine congrArg some (Prod.ext ?_ rfl)
    change F.toReverseInPort (F.wire.symm ((revOutEquiv F).symm _)) = _
    congr 2; apply (revOutEquiv F).injective; rw [Equiv.apply_symm_apply]
    have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .test cond) (x : k.InIdx),
        revInToOut k x = cast (by rw [show revNodeKind k =
          .assert cond by rw [h']; rfl]; rfl) () := by
      rintro _ rfl x; cases x; rfl
    exact Sigma.ext rfl (heq_of_eq (haux (F.kind v) hk i).symm)
  | assert cond =>
    set b : Bool := cast (by rw [hk]; rfl) i
    have hi : i = cast (by rw [hk]; rfl) b := cast_inIdx_eq hk i
    rw [hi, RevFlowchart.step_assert F _ _ v cond hk b] at h; split_ifs at h with hc
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; rw [Equiv.symm_apply_apply]
    have hkR : revNodeKind (F.kind v) = .test cond := by rw [hk]; rfl
    have hR := RevFlowchart.step_test F.reverse AffineOp2.apply LinearCond2.eval v cond hkR
      (revOutToIn (F.kind v) (cast (by rw [hk]; rfl) ())) p₁
    change RevFlowchart.step F.reverse AffineOp2.apply LinearCond2.eval
      (⟨v, (revOutToIn (F.kind v) (cast (by rw [hk]; rfl) ()) : (revNodeKind (F.kind v)).InIdx)⟩,
        p₁) = _
    rw [hR]; refine congrArg some (Prod.ext ?_ rfl)
    change F.toReverseInPort (F.wire.symm ((revOutEquiv F).symm _)) = _
    congr 2; apply (revOutEquiv F).injective; rw [Equiv.apply_symm_apply, hi, hc]
    have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .assert cond) (b' : Bool),
        revInToOut k (cast (by rw [h']; rfl) b') =
          cast (by rw [show revNodeKind k = .test cond by rw [h']; rfl]; rfl) b' := by
      rintro _ rfl _; rfl
    exact Sigma.ext rfl (heq_of_eq (haux (F.kind v) hk b).symm)

/-- Single-step forward execution of any `TwoLRFC` is injective
(`04-TuringCompleteSystem.tex:30-35`). -/
theorem TwoLRFC.step_injective {V : Type*} (F : TwoLRFC V) {c₁ c₂ c : FlowConfig F}
    (h₁ : F.step c₁ = some c) (h₂ : F.step c₂ = some c) : c₁ = c₂ := by
  rcases c₁ with ⟨port₁, p₁⟩; rcases c₂ with ⟨port₂, p₂⟩; rcases c with ⟨port, p⟩
  rcases Prod.mk.inj (Option.some.inj
    ((twoLRFC_step_fwd_reverse F port₁ port p₁ p h₁).symm.trans
      (twoLRFC_step_fwd_reverse F port₂ port p₂ p h₂))) with ⟨hport, hp⟩
  exact Prod.ext (F.wire.symm.injective (F.toReverseInPort.injective hport)) hp

/-- Forward steps of `F` and backward steps of `F.reverse` are exact partial inverses
(`04-TuringCompleteSystem.tex:30-35`). -/
theorem TwoLRFC.step_iff_reverse_step {V : Type*} (F : TwoLRFC V)
    (port₁ port₂ : FlowInPort F.kind) (p₁ p₂ : ℚ × ℚ) :
    F.step (port₁, p₁) = some (port₂, p₂) ↔
      F.reverse.step (F.toReverseInPort (F.wire.symm port₂), p₂) =
        some (F.toReverseInPort (F.wire.symm port₁), p₁) := by
  refine ⟨twoLRFC_step_fwd_reverse F port₁ port₂ p₁ p₂, fun hRev => ?_⟩
  rw [TwoLRFC.step_eq] at hRev; rw [TwoLRFC.step_eq]
  rcases hp₂ : F.wire.symm port₂ with ⟨v, o⟩; rw [hp₂] at hRev
  have hport₂ : port₂ = F.wire ⟨v, o⟩ := by rw [← hp₂, Equiv.apply_symm_apply]
  cases hk : F.kind v with
  | halt => exact Empty.elim (cast (by rw [hk]; rfl) o)
  | start =>
    have hv : v = F.start := F.unique_start v hk; subst hv
    have hst : F.toReverseInPort ⟨F.start, o⟩ = F.reverse.haltInPort := by
      rw [RevFlowchart.haltInPort_eq]; refine Sigma.ext rfl (heq_of_eq ?_)
      have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .start) (x : k.OutIdx),
          revOutToIn k x = cast (by rw [show revNodeKind k = .halt by rw [h']; rfl]; rfl) () := by
        rintro _ rfl x; cases x; rfl
      exact haux (F.kind F.start) hk o
    rw [hst, RevFlowchart.step_halt] at hRev; cases hRev
  | step op =>
    have hkR : revNodeKind (F.kind v) = .step op.inv := by rw [hk]; rfl
    have hR := RevFlowchart.step_step F.reverse AffineOp2.apply LinearCond2.eval v op.inv hkR
      (revOutToIn (F.kind v) o) p₂
    change RevFlowchart.step F.reverse AffineOp2.apply LinearCond2.eval
      (⟨v, (revOutToIn (F.kind v) o : (revNodeKind (F.kind v)).InIdx)⟩, p₂) = _ at hRev
    rw [hR] at hRev; rcases Prod.mk.inj (Option.some.inj hRev) with ⟨hwp, hp1⟩
    have hport₁ : port₁ = ⟨v, (revInToOut (F.kind v)).symm (cast (by rw [hkR]; rfl) ())⟩ :=
      (F.wire.symm.injective (F.toReverseInPort.injective hwp)).symm
    rw [hport₁, hport₂, ← hp1,
      RevFlowchart.step_step F _ _ v op hk]; simp only [AffineOp2.apply_inv]
    refine congrArg some (Prod.ext (congrArg F.wire (Sigma.ext rfl (heq_of_eq ?_))) rfl)
    have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (_ : k = .step op) (a b : k.OutIdx),
        a = b := by rintro _ rfl a b; cases a; cases b; rfl
    exact haux (F.kind v) hk _ o
  | test cond =>
    have hkR : revNodeKind (F.kind v) = .assert cond := by rw [hk]; rfl
    set b : Bool := cast (by rw [hk]; rfl) o
    have ho : o = cast (by rw [hk]; rfl) b := cast_outIdx_eq hk o
    have hcast : (revOutToIn (F.kind v) o : (revNodeKind (F.kind v)).InIdx) =
        cast (by rw [hkR]; rfl) b := by
      rw [ho]
      have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .test cond) (b' : Bool),
          revOutToIn k (cast (by rw [h']; rfl) b') =
            cast (by rw [show revNodeKind k = .assert cond by rw [h']; rfl]; rfl) b' := by
        rintro _ rfl _; rfl
      exact haux (F.kind v) hk b
    have hR := RevFlowchart.step_assert F.reverse AffineOp2.apply LinearCond2.eval v cond hkR b p₂
    change RevFlowchart.step F.reverse AffineOp2.apply LinearCond2.eval
      (⟨v, (revOutToIn (F.kind v) o : (revNodeKind (F.kind v)).InIdx)⟩, p₂) = _ at hRev
    rw [hcast] at hRev
    have hRev' := hR.symm.trans hRev
    split_ifs at hRev' with hc
    rcases Prod.mk.inj (Option.some.inj hRev') with ⟨hwp, hp1⟩
    have hport₁ : port₁ = ⟨v, (revInToOut (F.kind v)).symm (cast (by rw [hkR]; rfl) ())⟩ :=
      (F.wire.symm.injective (F.toReverseInPort.injective hwp)).symm
    rw [hport₁, hport₂, ← hp1, RevFlowchart.step_test F _ _ v cond hk, hc, ← ho]
  | assert cond =>
    have hkR : revNodeKind (F.kind v) = .test cond := by rw [hk]; rfl
    have hR := RevFlowchart.step_test F.reverse AffineOp2.apply LinearCond2.eval v cond hkR
      (revOutToIn (F.kind v) o) p₂
    change RevFlowchart.step F.reverse AffineOp2.apply LinearCond2.eval
      (⟨v, (revOutToIn (F.kind v) o : (revNodeKind (F.kind v)).InIdx)⟩, p₂) = _ at hRev
    rw [hR] at hRev; rcases Prod.mk.inj (Option.some.inj hRev) with ⟨hwp, hp1⟩
    have hport₁ : port₁ = ⟨v, (revInToOut (F.kind v)).symm
        (cast (by rw [hkR]; rfl) (cond.eval p₂))⟩ :=
      (F.wire.symm.injective (F.toReverseInPort.injective hwp)).symm
    have hcast : (revInToOut (F.kind v)).symm (cast (by rw [hkR]; rfl) (cond.eval p₂)) =
        cast (by rw [hk]; rfl) (cond.eval p₂) := by
      apply (revInToOut (F.kind v)).injective; rw [Equiv.apply_symm_apply]
      have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (h' : k = .assert cond) (b' : Bool),
          revInToOut k (cast (by rw [h']; rfl) b') =
            cast (by rw [show revNodeKind k = .test cond by rw [h']; rfl]; rfl) b' := by
        rintro _ rfl _; rfl
      exact (haux (F.kind v) hk _).symm
    rw [hport₁, hcast, hport₂, ← hp1,
      RevFlowchart.step_assert F _ _ v cond hk (cond.eval p₂),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    refine congrArg some (Prod.ext (congrArg F.wire (Sigma.ext rfl (heq_of_eq ?_))) rfl)
    have haux : ∀ (k : FlowNodeKind AffineOp2 LinearCond2) (_ : k = .assert cond) (a b : k.OutIdx),
        a = b := by rintro _ rfl a b; cases a; cases b; rfl
    exact haux (F.kind v) hk _ o

private lemma list_findSome_of_unique {α β : Type*} {l : List α} (hnd : l.Nodup)
    (f : α → Option β) (y : β)
    (huniq : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → (f a₁).isSome → f a₂ = none) :
    l.findSome? f = some y ↔ ∃ a ∈ l, f a = some y := by
  rw [List.findSome?_eq_some_iff]
  refine ⟨fun ⟨l₁, a, l₂, hEq, ha, _⟩ => ⟨a, by rw [hEq]; simp, ha⟩, fun ⟨a, hmem, ha⟩ => ?_⟩
  rcases List.append_of_mem hmem with ⟨l₁, l₂, hEq⟩
  refine ⟨l₁, a, l₂, hEq, ha, fun a' ha' => ?_⟩
  have hne : a ≠ a' := by
    rw [hEq, List.nodup_append] at hnd
    rintro rfl; exact hnd.2.2 a ha' a (List.mem_cons_self ..) rfl
  exact huniq a hmem a' (by rw [hEq]; exact List.mem_append_left _ ha') hne (by simp [ha])

/-- Forward transition characterization of a `QuadRTM`. -/
theorem QuadRTM.step_eq_some_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (c₁ c₂ : RTMConfig Q) : M.step c₁ = some c₂ ↔ ∃ r ∈ M.rules, r.applyConfig c₁ = some c₂ := by
  rw [QuadRTM.step_eq_findSome]
  refine list_findSome_of_unique M.nodup _ c₂ fun r₁ hr₁ r₂ hr₂ hne h1 => ?_
  cases h2 : r₂.applyConfig c₁ with
  | none => rfl
  | some c' =>
    rcases Option.isSome_iff_exists.mp h1 with ⟨c'', h1'⟩
    have hsrc : ∀ (t : RTMTrans Q) c, t.applyConfig c₁ = some c → t.src = c₁.1 := by
      intro t c ht; cases t <;>
        simp only [RTMTrans.applyConfig_comp, RTMTrans.applyConfig_move] at ht
      · split_ifs at ht with hc; exact hc.1.symm
      · split_ifs at ht with hc; exact hc.symm
    rcases M.forwardDet r₁ hr₁ r₂ hr₂ hne ((hsrc r₁ c'' h1').trans (hsrc r₂ c' h2).symm) with
      ⟨_, _, _, _, _, _, _, rfl, rfl, hxne⟩
    simp only [RTMTrans.applyConfig_comp] at h1' h2
    split_ifs at h1' with hc1; split_ifs at h2 with hc2
    exact absurd (hc1.2.symm.trans hc2.2) hxne

/-- Backward transition characterization of a `QuadRTM`. -/
theorem QuadRTM.stepBack_eq_some_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (c₂ c₁ : RTMConfig Q) :
    M.stepBack c₂ = some c₁ ↔ ∃ r ∈ M.rules, r.applyConfigBack c₂ = some c₁ := by
  rw [QuadRTM.stepBack_eq_findSome]
  refine list_findSome_of_unique M.nodup _ c₁ fun r₁ hr₁ r₂ hr₂ hne h1 => ?_
  cases h2 : r₂.applyConfigBack c₂ with
  | none => rfl
  | some c' =>
    rcases Option.isSome_iff_exists.mp h1 with ⟨c'', h1'⟩
    have hdst : ∀ (t : RTMTrans Q) c, t.applyConfigBack c₂ = some c → t.dst = c₂.1 := by
      intro t c ht; cases t <;>
        simp only [RTMTrans.applyConfigBack_comp, RTMTrans.applyConfigBack_move] at ht
      · split_ifs at ht with hc; exact hc.1.symm
      · split_ifs at ht with hc; exact hc.symm
    rcases M.backwardDet r₁ hr₁ r₂ hr₂ hne ((hdst r₁ c'' h1').trans (hdst r₂ c' h2).symm) with
      ⟨_, _, _, _, _, _, _, rfl, rfl, hzne⟩
    simp only [RTMTrans.applyConfigBack_comp] at h1' h2
    split_ifs at h1' with hc1; split_ifs at h2 with hc2
    exact absurd (hc1.2.symm.trans hc2.2) hzne

/-- Forward and backward steps of a `QuadRTM` are exact partial inverses
(Definition 4, `05-2LRFC-Completeness.tex:21-26`). -/
theorem QuadRTM.step_iff_stepBack {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (c₁ c₂ : RTMConfig Q) : M.step c₁ = some c₂ ↔ M.stepBack c₂ = some c₁ := by
  rw [QuadRTM.step_eq_some_iff, QuadRTM.stepBack_eq_some_iff]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rcases c₁ with ⟨q₁, T₁⟩; rcases c₂ with ⟨q₂, T₂⟩
  cases r with
  | comp p x z q =>
    simp only [RTMTrans.applyConfig_comp, RTMTrans.applyConfigBack_comp]; constructor
    · intro h; split_ifs at h with hc; rcases hc with ⟨rfl, hx⟩
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      rcases T₁ with ⟨hT, l, r⟩; dsimp at hx; subst hx; simp [Turing.Tape.write]
    · intro h; split_ifs at h with hc; rcases hc with ⟨rfl, hz⟩
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      rcases T₂ with ⟨hT, l, r⟩; dsimp at hz; subst hz; simp [Turing.Tape.write]
  | move p d q =>
    simp only [RTMTrans.applyConfig_move, RTMTrans.applyConfigBack_move]; constructor
    · intro h; split_ifs at h with hc; subst hc
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; simp [RTMDir.applyTape_opp_cancel]
    · intro h; split_ifs at h with hc; subst hc
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      have hopp : d.opp.opp = d := by cases d <;> rfl
      have hcancel := RTMDir.applyTape_opp_cancel d.opp T₂
      rw [hopp] at hcancel; simp [hcancel]


end

end Papers.arxiv_2606_24218
