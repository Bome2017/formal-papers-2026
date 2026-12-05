module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.MerkleDamgard
public import Papers.arxiv_2606_29389.KeccakCircuit
import Mathlib.Tactic.Ring

/-!
# Merkle–Damgård Construction and Threshold-Circuit Scaling Laws

This module formalizes Section 2.4 (`bg:MD`, Algorithm 1), Section 4.2 (`subsec:md`), and
Appendix C (`app:MD_experiments`, Table 3) of Domunco, Draguns, Torr, Robinson, and
Schroeder de Witt, *Exploring the Cryptographic Limits of Transformer Networks*
(`arXiv:2606.29389`).

## Main definitions

* `Papers.arxiv_2606_29389.mdIter`: Algorithm 1 (iterated compression starting from the
  all-zero chaining value, Section 2.4).
* `Papers.arxiv_2606_29389.mdPad`: length-appended Merkle–Damgård padding
  `x₀ ‖ pad_0 ‖ pad_len` (Section 2.4, lines 181–190).
* `Papers.arxiv_2606_29389.truncateOutputLayer`: zero-layer output projection restricting
  the final gate layer of any nonempty `LayeredThresholdCircuit`.
* `Papers.arxiv_2606_29389.mdCircuit`: general strictly layered threshold circuit for
  Merkle–Damgård given an arbitrary layered compression circuit `comp` (Section 4.2).
* `Papers.arxiv_2606_29389.mdKeccakCompressionCircuit`, `mdKeccakCircuit`:
  instantiation with the toy Keccak compression function `depth_c = 3 + 6 * nRounds` and
  `width_c = 11 * 25 * 2^l` (Section 4.2 & Appendix C).

## Main results

* `Papers.arxiv_2606_29389.ofFn_mdIter_eq_cslib`:
  exact bridge from `mdIter` to `Cslib.Crypto.merkleDamgardChain`.
* `Papers.arxiv_2606_29389.mdPad_injective`:
  distinct messages of length `< 2^bSize` never pad to the same padded string.
* `Papers.arxiv_2606_29389.eval_mdCircuit`, `depth_mdCircuit`, `width_mdCircuit`:
  exact correctness, depth `1 + comp.depth * nBlocks + 1` (Eq. 11), and width
  `comp.width + (nBlocks - 1) * bSize` (Eq. 12).
* `Papers.arxiv_2606_29389.mdCircuit_width_bound`, `mdCircuit_depth_bound`:
  asymptotic scaling laws (Eqs. 13–14).
* `Papers.arxiv_2606_29389.md_table3_verified`:
  exact verification of all 32 tested configurations in Table 3 (`tab:md-sequential-formula-check`).
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib LayeredThresholdCircuit

/-! ### 1. Algorithm 1, Length-Appended Padding, and `Cslib` Bridge (Section 2.4) -/

/-- Merkle–Damgård iterated compression (Algorithm 1, Section 2.4 lines 168–179):
starting from `result := 0` (`cSize` zero bits), iteratively compute
`result := F₀ (result, x[i])` across all `bSize`-bit message blocks. -/
@[expose]
def mdIter {cSize bSize : ℕ} (F₀ : BitString (cSize + bSize) → BitString cSize)
    (blocks : List (BitString bSize)) : BitString cSize :=
  blocks.foldl (fun acc blk ↦ F₀ (Fin.append acc blk)) (fun _ ↦ false)

private theorem ofFn_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      have ha : (⟨i, h1⟩ : Fin (a + b)) = Fin.castAdd b ⟨i, hi⟩ := Fin.ext rfl
      rw [ha, Fin.append_left]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hb : (⟨i, h1⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hb, Fin.append_right]

/-- Bridge to `Cslib.Crypto.merkleDamgardChain`: when a list-level compression function `h k`
agrees with `F₀` on concatenated `(cSize + bSize)`-bit strings, `List.ofFn (mdIter F₀ blocks)`
equals `Cslib.Crypto.merkleDamgardChain h k (List.replicate cSize false) (blocks.map List.ofFn)`. -/
theorem ofFn_mdIter_eq_cslib {cSize bSize : ℕ}
    (F₀ : BitString (cSize + bSize) → BitString cSize)
    (h : List Bool → List Bool → List Bool) (k : List Bool)
    (hF : ∀ (acc : BitString cSize) (blk : BitString bSize),
      h k (List.ofFn acc ++ List.ofFn blk) = List.ofFn (F₀ (Fin.append acc blk)))
    (blocks : List (BitString bSize)) :
    List.ofFn (mdIter F₀ blocks) =
      Cslib.Crypto.merkleDamgardChain h k (List.replicate cSize false)
        (blocks.map List.ofFn) := by
  have hgen : ∀ (iv : BitString cSize) (bs : List (BitString bSize)),
      List.ofFn (bs.foldl (fun acc blk ↦ F₀ (Fin.append acc blk)) iv) =
        Cslib.Crypto.merkleDamgardChain h k (List.ofFn iv) (bs.map List.ofFn) := by
    intro iv bs
    induction bs generalizing iv with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons, List.map_cons, Cslib.Crypto.merkleDamgardChain_cons, hF]
      exact ih (F₀ (Fin.append iv b))
  have hiv : List.ofFn (fun _ : Fin cSize ↦ false) = List.replicate cSize false := by
    apply List.ext_getElem <;> simp
  rw [mdIter, hgen, hiv]

/-- Binary encoding of a natural number `n` in `bSize` least-significant-first bits. -/
@[expose]
def natToBitsLE (bSize n : ℕ) : List Bool :=
  List.ofFn fun i : Fin bSize ↦ decide ((n / 2 ^ i.val) % 2 = 1)

private theorem natToBitsLE_length (bSize n : ℕ) : (natToBitsLE bSize n).length = bSize := by
  simp [natToBitsLE]

private theorem natToBitsLE_injective {bSize m n : ℕ} (hm : m < 2 ^ bSize) (hn : n < 2 ^ bSize)
    (heq : natToBitsLE bSize m = natToBitsLE bSize n) : m = n := by
  induction bSize generalizing m n with
  | zero => omega
  | succ k ih =>
    have hbit : ∀ i : Fin (k + 1),
        decide ((m / 2 ^ i.val) % 2 = 1) = decide ((n / 2 ^ i.val) % 2 = 1) := by
      intro i
      have hi := congrArg (fun l ↦ l[i.val]?) heq
      simp only [natToBitsLE, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
      exact hi
    have h0 : m % 2 = n % 2 := by
      have := hbit 0
      simp only [Fin.val_zero, pow_zero, Nat.div_one, decide_eq_decide] at this
      omega
    have hdiv : natToBitsLE k (m / 2) = natToBitsLE k (n / 2) := by
      apply List.ext_getElem
      · simp [natToBitsLE]
      · intro i h1 _
        rw [natToBitsLE_length] at h1
        have hs := hbit ⟨i + 1, by omega⟩
        simp only [natToBitsLE, List.getElem_ofFn, pow_succ', Nat.div_div_eq_div_mul] at hs ⊢
        exact hs
    have hq := ih (by omega : m / 2 < 2 ^ k) (by omega : n / 2 < 2 ^ k) hdiv
    omega

/-- Merkle–Damgård padding `x = x₀ ‖ pad_0 ‖ pad_len` (Section 2.4, lines 181–190):
pads `x₀` with zeros to a multiple of `bSize` and appends a `bSize`-bit length block. -/
@[expose]
def mdPad (bSize : ℕ) (x₀ : List Bool) : List Bool :=
  let pad0Len := (bSize - x₀.length % bSize) % bSize
  x₀ ++ List.replicate pad0Len false ++ natToBitsLE bSize x₀.length

/-- The padded length `|mdPad bSize x₀|` is always a positive multiple of `bSize`
when `1 ≤ bSize`. -/
theorem dvd_length_mdPad {bSize : ℕ} (hb : 1 ≤ bSize) (x₀ : List Bool) :
    bSize ∣ (mdPad bSize x₀).length := by
  unfold mdPad
  simp only [List.length_append, List.length_replicate, natToBitsLE_length]
  have hlt : x₀.length % bSize < bSize := Nat.mod_lt _ (by omega)
  have hmod : (x₀.length + (bSize - x₀.length % bSize) % bSize + bSize) % bSize = 0 := by
    rw [Nat.add_mod_right, Nat.add_mod, Nat.mod_mod]
    by_cases hz : x₀.length % bSize = 0
    · simp [hz]
    · have hsub : bSize - x₀.length % bSize < bSize := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have : x₀.length % bSize + (bSize - x₀.length % bSize) = bSize := by omega
      rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero hmod

/-- **Section 2.4 (lines 185–190)**: Appending the binary length block makes Merkle–Damgård
padding injective on all messages of length `< 2^bSize`. -/
theorem mdPad_injective {bSize : ℕ} {x₁ x₂ : List Bool}
    (h1 : x₁.length < 2 ^ bSize) (h2 : x₂.length < 2 ^ bSize)
    (heq : mdPad bSize x₁ = mdPad bSize x₂) : x₁ = x₂ := by
  unfold mdPad at heq
  have hlen_eq := congrArg List.length heq
  simp only [List.length_append, List.length_replicate, natToBitsLE_length] at hlen_eq
  have hdrop : (x₁ ++ List.replicate ((bSize - x₁.length % bSize) % bSize) false).length =
      (x₂ ++ List.replicate ((bSize - x₂.length % bSize) % bSize) false).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  have hsuf : natToBitsLE bSize x₁.length = natToBitsLE bSize x₂.length := by
    have := congrArg
      (List.drop (x₁ ++ List.replicate ((bSize - x₁.length % bSize) % bSize) false).length) heq
    rw [List.drop_left, hdrop, List.drop_left] at this
    exact this
  have hxlen : x₁.length = x₂.length := natToBitsLE_injective h1 h2 hsuf
  have hpref : x₁ = x₂ := by
    have := congrArg (List.take x₁.length) heq
    rw [List.append_assoc, List.append_assoc, List.take_left, hxlen, List.take_left] at this
    exact this
  exact hpref

/-! ### 2. Zero-Layer Output Projection and General MD Circuit (Section 4.2, Eqs. 11–14) -/

/-- Project the outputs of a nonempty `LayeredThresholdCircuit n m` along `f : Fin m' → Fin m`
by restricting its final threshold layer (0 added layers). -/
@[expose]
def truncateOutputLayer {m' : ℕ} :
    {n m : ℕ} → (f : Fin m' → Fin m) → (c : LayeredThresholdCircuit n m) →
      0 < c.depth → LayeredThresholdCircuit n m'
  | _, _, _, .nil _, h => absurd h (Nat.lt_irrefl 0)
  | _, _, f, .cons L (.nil _), _ => .single ⟨fun j ↦ L.gates (f j)⟩
  | _, _, f, .cons L (.cons L' rest'), _ =>
    .cons L (truncateOutputLayer f (.cons L' rest') (by simp))

/-- `truncateOutputLayer` composes circuit evaluation with `f` on the output side. -/
@[simp]
theorem eval_truncateOutputLayer {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) (x : BitString n) :
    (truncateOutputLayer f c hc).eval x = c.eval x ∘ f := by
  induction c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest ih =>
    cases rest with
    | nil _ => rfl
    | cons L' rest' =>
      simpa only [truncateOutputLayer, eval_cons] using ih f (by simp) (L.eval x)

/-- `truncateOutputLayer` preserves circuit depth identically. -/
@[simp]
theorem depth_truncateOutputLayer {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) :
    (truncateOutputLayer f c hc).depth = c.depth := by
  induction c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest ih =>
    cases rest with
    | nil _ => rfl
    | cons L' rest' =>
      rw [truncateOutputLayer, depth_cons, ih f (by simp)]
      rfl

/-- When `m' ≤ m`, `truncateOutputLayer` never increases circuit width. -/
theorem width_truncateOutputLayer_le {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) (hle : m' ≤ m) :
    (truncateOutputLayer f c hc).width ≤ c.width := by
  induction c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest ih =>
    cases rest with
    | nil _ =>
      simp only [truncateOutputLayer, width_single, width_cons, width_nil]
      omega
    | cons L' rest' =>
      have hrec := ih f (by simp) hle
      simp only [truncateOutputLayer, width_cons] at hrec ⊢
      omega

private theorem truncateOutputLayer_cons_of_pos {n mid m m' : ℕ} (f : Fin m' → Fin m)
    (L : ThresholdLayer n mid) (rest : LayeredThresholdCircuit mid m) (hrest : 0 < rest.depth) :
    truncateOutputLayer f (.cons L rest) (by simp) =
      .cons L (truncateOutputLayer f rest hrest) := by
  cases rest with
  | nil _ => exact absurd hrest (Nat.lt_irrefl 0)
  | cons _ _ => rfl

private theorem truncateOutputLayer_append {n mid m m' : ℕ} (f : Fin m' → Fin m)
    (a : LayeredThresholdCircuit n mid) (b : LayeredThresholdCircuit mid m) (hb : 0 < b.depth) :
    truncateOutputLayer f (a.append b) (by simp; omega) =
      a.append (truncateOutputLayer f b hb) := by
  induction a with
  | nil _ => rfl
  | cons L rest ih =>
    change truncateOutputLayer f (.cons L (rest.append b)) (by simp) =
      .cons L (rest.append (truncateOutputLayer f b hb))
    rw [truncateOutputLayer_cons_of_pos f L (rest.append b) (by simp; omega), ih b hb]

private theorem width_truncateOutputLayer_le_max {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) :
    (truncateOutputLayer f c hc).width ≤ max c.width m' := by
  induction c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest ih =>
    cases rest with
    | nil _ => simp [truncateOutputLayer]
    | cons L' rest' =>
      have hrec := ih f (by simp)
      simp only [truncateOutputLayer, width_cons] at hrec ⊢
      omega

/-- When `c` has a strictly wider earlier layer (`m' ≤ c.width` and `m ≤ c.width`, with the
maximum attained strictly before the final layer when `m' < m`), or more generally when
`c = c₁.append c₂` with `c₂.width ≤ c₁.width` and `m' ≤ c₁.width`, width is preserved. -/
theorem width_truncateOutputLayer_eq_of_append {n mid m m' : ℕ} (f : Fin m' → Fin m)
    (c₁ : LayeredThresholdCircuit n mid) (c₂ : LayeredThresholdCircuit mid m)
    (hc₂ : 0 < c₂.depth) (h1 : c₂.width ≤ c₁.width) (h2 : m' ≤ c₁.width) :
    (truncateOutputLayer f (c₁.append c₂) (by simp; omega)).width = c₁.width := by
  rw [truncateOutputLayer_append f c₁ c₂ hc₂, width_append]
  have hle_b := width_truncateOutputLayer_le_max f c₂ hc₂
  omega

/-- Initial zero-chain layer carrying all `nBlocks * bSize` input bits (Section 4.2, line 392). -/
@[expose]
def mdInitLayer (cSize p : ℕ) : ThresholdLayer p (cSize + p) where
  gates := Fin.addCases
    (fun _ ↦ IntThresholdGate.const p false)
    (fun i ↦ IntThresholdGate.copy i)

/-- Left-block (zero chain) gate of `mdInitLayer`. -/
theorem gates_mdInitLayer_left (cSize p : ℕ) (a : Fin cSize) :
    (mdInitLayer cSize p).gates (Fin.castAdd p a) = IntThresholdGate.const p false := by
  simp [mdInitLayer]

/-- Right-block (carried input) gate of `mdInitLayer`. -/
theorem gates_mdInitLayer_right (cSize p : ℕ) (b : Fin p) :
    (mdInitLayer cSize p).gates (Fin.natAdd cSize b) = IntThresholdGate.copy b := by
  simp [mdInitLayer]

@[simp]
theorem eval_mdInitLayer (cSize p : ℕ) (x : BitString p) :
    (mdInitLayer cSize p).eval x = Fin.append (fun _ ↦ false) x := by
  funext j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · rw [ThresholdLayer.eval_gate, gates_mdInitLayer_left, IntThresholdGate.eval_const,
      Fin.append_left]
  · rw [ThresholdLayer.eval_gate, gates_mdInitLayer_right, IntThresholdGate.eval_copy,
      Fin.append_right]

private theorem md_eval_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (c : LayeredThresholdCircuit n₁ m) (x : BitString n₂) :
    (h ▸ c).eval x = c.eval (x ∘ Fin.cast h) := by
  subst h; rfl

private theorem md_depth_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂) (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).depth = c.depth := by
  subst h; rfl

private theorem md_width_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂) (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).width = c.width := by
  subst h; rfl

/-- Sequential Merkle–Damgård loop applying `comp` across `nBlocks` `bSize`-bit blocks while
carrying all unabsorbed bits. -/
@[expose]
def mdLoop {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize) :
    (nBlocks : ℕ) → LayeredThresholdCircuit (cSize + nBlocks * bSize) cSize
  | 0 => (show cSize = cSize + 0 * bSize by simp) ▸ .nil cSize
  | k + 1 =>
    have hsplit : (cSize + bSize) + k * bSize = cSize + (k + 1) * bSize := by ring
    (hsplit ▸ (comp.carry (k * bSize))).append (mdLoop comp k)

/-- Evaluating `mdLoop comp nBlocks` computes `mdIter`-style block folding starting from `acc`. -/
theorem eval_mdLoop {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize) :
    ∀ (nBlocks : ℕ) (acc : BitString cSize) (blocks : Fin nBlocks → BitString bSize),
      (mdLoop comp nBlocks).eval (Fin.append acc (flattenBlocks blocks)) =
        (List.ofFn blocks).foldl (fun a blk ↦ comp.eval (Fin.append a blk)) acc
  | 0, acc, blocks => by
    unfold mdLoop
    rw [md_eval_eqRec_in]
    simp only [eval_nil, List.ofFn_zero, List.foldl_nil]
    funext i
    simp only [Function.comp_apply]
    have hi : Fin.cast (show cSize = cSize + 0 * bSize by simp) i = Fin.castAdd (0 * bSize) i :=
      Fin.ext rfl
    rw [hi, Fin.append_left]
  | k + 1, acc, blocks => by
    unfold mdLoop
    dsimp only
    have hsplit : (cSize + bSize) + k * bSize = cSize + (k + 1) * bSize := by ring
    rw [eval_append, md_eval_eqRec_in hsplit]
    have hin :
        Fin.append acc (flattenBlocks blocks) ∘ Fin.cast hsplit =
          Fin.append (Fin.append acc (blocks 0))
            (flattenBlocks (fun i : Fin k ↦ blocks i.succ)) := by
      funext idx
      simp only [Function.comp_apply]
      by_cases h1 : idx.val < cSize
      · have ha : Fin.cast hsplit idx = Fin.castAdd ((k + 1) * bSize) ⟨idx.val, h1⟩ := Fin.ext rfl
        have hb : idx = Fin.castAdd (k * bSize) (Fin.castAdd bSize ⟨idx.val, h1⟩) := Fin.ext rfl
        rw [ha, Fin.append_left]
        conv_rhs => rw [hb, Fin.append_left, Fin.append_left]
      · have hb_pos : 0 < bSize := by
          by_contra h0
          have hb0 : bSize = 0 := by omega
          have hidx : idx.val < cSize + bSize + k * bSize := idx.isLt
          have hzero : bSize + k * bSize = 0 := by rw [hb0]; simp
          omega
        by_cases h2 : idx.val < cSize + bSize
        · have ha : Fin.cast hsplit idx =
              Fin.natAdd cSize ⟨idx.val - cSize, by omega⟩ := Fin.ext (by dsimp; omega)
          have hb : idx = Fin.castAdd (k * bSize)
              (Fin.natAdd cSize ⟨idx.val - cSize, by omega⟩) := Fin.ext (by dsimp; omega)
          rw [ha, Fin.append_right]
          conv_rhs => rw [hb, Fin.append_left, Fin.append_right]
          rw [flattenBlocks_get blocks _ hb_pos]
          have hdiv : (idx.val - cSize) / bSize = 0 := Nat.div_eq_of_lt (by omega)
          have hmod : (idx.val - cSize) % bSize = idx.val - cSize := Nat.mod_eq_of_lt (by omega)
          have h0 : (⟨(idx.val - cSize) / bSize,
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm (k + 1) bSize))⟩ :
              Fin (k + 1)) = 0 := Fin.ext hdiv
          have hm : (⟨(idx.val - cSize) % bSize, Nat.mod_lt _ hb_pos⟩ : Fin bSize) =
              ⟨idx.val - cSize, by omega⟩ := Fin.ext hmod
          exact congrArg₂ blocks h0 hm
        · have ha : Fin.cast hsplit idx =
              Fin.natAdd cSize ⟨idx.val - cSize, by omega⟩ := Fin.ext (by dsimp; omega)
          have hb : idx = Fin.natAdd (cSize + bSize)
              ⟨idx.val - (cSize + bSize), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha, Fin.append_right]
          conv_rhs => rw [hb, Fin.append_right]
          rw [flattenBlocks_get blocks _ hb_pos, flattenBlocks_get _ _ hb_pos]
          have hdiv : (idx.val - cSize) / bSize = (idx.val - (cSize + bSize)) / bSize + 1 := by
            have heq : idx.val - cSize = (idx.val - (cSize + bSize)) + bSize := by omega
            rw [heq, Nat.add_div_right _ hb_pos]
          have hmod : (idx.val - cSize) % bSize = (idx.val - (cSize + bSize)) % bSize := by
            have heq : idx.val - cSize = (idx.val - (cSize + bSize)) + bSize := by omega
            rw [heq, Nat.add_mod_right]
          have h0 : (⟨(idx.val - cSize) / bSize,
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm (k + 1) bSize))⟩ :
              Fin (k + 1)) =
              (⟨(idx.val - (cSize + bSize)) / bSize,
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm k bSize))⟩ :
                Fin k).succ := Fin.ext hdiv
          have hm : (⟨(idx.val - cSize) % bSize, Nat.mod_lt _ hb_pos⟩ : Fin bSize) =
              ⟨(idx.val - (cSize + bSize)) % bSize, Nat.mod_lt _ hb_pos⟩ := Fin.ext hmod
          exact congrArg₂ blocks h0 hm
    rw [hin, eval_carry, eval_mdLoop comp k (comp.eval (Fin.append acc (blocks 0)))
      (fun i ↦ blocks i.succ), List.ofFn_succ, List.foldl_cons]

/-- Exact depth of `mdLoop comp nBlocks` is `comp.depth * nBlocks`. -/
@[simp]
theorem depth_mdLoop {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    (nBlocks : ℕ) :
    (mdLoop comp nBlocks).depth = comp.depth * nBlocks := by
  induction nBlocks with
  | zero =>
    unfold mdLoop
    rw [md_depth_eqRec_in]
    simp
  | succ k ih =>
    unfold mdLoop
    dsimp only
    rw [depth_append, md_depth_eqRec_in, depth_carry, ih]
    ring

private theorem width_mdLoop_zero {cSize bSize : ℕ}
    (comp : LayeredThresholdCircuit (cSize + bSize) cSize) :
    (mdLoop comp 0).width = 0 := by
  unfold mdLoop
  rw [md_width_eqRec_in]
  rfl

/-- Exact width of `mdLoop comp nBlocks` for `1 ≤ nBlocks` and `1 ≤ comp.depth`:
`comp.width + (nBlocks - 1) * bSize`. -/
theorem width_mdLoop {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    (hd : 0 < comp.depth) :
    ∀ {nBlocks : ℕ}, 1 ≤ nBlocks →
      (mdLoop comp nBlocks).width = comp.width + (nBlocks - 1) * bSize
  | 0, h => by omega
  | 1, _ => by
    unfold mdLoop
    dsimp only
    rw [width_append, md_width_eqRec_in, width_carry _ _ hd, width_mdLoop_zero]
    simp
  | k + 2, _ => by
    have ih := width_mdLoop comp hd (nBlocks := k + 1) (by omega)
    unfold mdLoop
    dsimp only
    rw [width_append, md_width_eqRec_in, width_carry _ _ hd, ih]
    have hmul : (k + 1) * bSize = k * bSize + bSize := by ring
    have hs1 : (k + 2 - 1) * bSize = (k + 1) * bSize := rfl
    have hs2 : (k + 1 - 1) * bSize = k * bSize := rfl
    rw [hs1, hs2, hmul]
    omega

/-- Complete strictly layered threshold circuit for the Merkle–Damgård construction
(Section 4.2): 1 chain-init layer + `nBlocks` compression stages + 1 output layer. -/
@[expose]
def mdCircuit {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    (nBlocks : ℕ) : LayeredThresholdCircuit (nBlocks * bSize) cSize :=
  .cons (mdInitLayer cSize (nBlocks * bSize))
    ((mdLoop comp nBlocks).append (.single (ThresholdLayer.idLayer cSize)))

/-- `mdCircuit comp nBlocks` computes `mdIter comp.eval` (Algorithm 1) identically. -/
theorem eval_mdCircuit {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    (nBlocks : ℕ) (blocks : Fin nBlocks → BitString bSize) :
    (mdCircuit comp nBlocks).eval (flattenBlocks blocks) =
      mdIter comp.eval (List.ofFn blocks) := by
  simp only [mdCircuit, eval_cons, eval_mdInitLayer, eval_append, eval_mdLoop, eval_single,
    ThresholdLayer.eval_idLayer, mdIter]

/-- **Section 4.2, Eq. (11)**: Exact Merkle–Damgård circuit depth is
`1 + comp.depth * nBlocks + 1`. -/
theorem depth_mdCircuit {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    (nBlocks : ℕ) :
    (mdCircuit comp nBlocks).depth = 1 + comp.depth * nBlocks + 1 := by
  simp only [mdCircuit, depth_cons, depth_append, depth_mdLoop, depth_single]
  omega

/-- **Section 4.2, Eq. (12)**: Exact Merkle–Damgård circuit width is
`comp.width + (nBlocks - 1) * bSize` whenever `1 ≤ nBlocks`, `0 < comp.depth`, and
`cSize + bSize ≤ comp.width`. -/
theorem width_mdCircuit {cSize bSize : ℕ} (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    {nBlocks : ℕ} (hb : 1 ≤ nBlocks) (hd : 0 < comp.depth) (hw : cSize + bSize ≤ comp.width) :
    (mdCircuit comp nBlocks).width = comp.width + (nBlocks - 1) * bSize := by
  simp only [mdCircuit, width_cons, width_append, width_mdLoop comp hd hb, width_single]
  have hblk : nBlocks * bSize = bSize + (nBlocks - 1) * bSize := by
    cases nBlocks with
    | zero => omega
    | succ k => simp [Nat.add_mul, Nat.add_comm]
  omega

/-- **Section 4.2, Eq. (13)**: Asymptotic width scaling
`width_MD_c = O(width_c + (N_b - 1) * bSize)` with explicit constant `1`. -/
theorem mdCircuit_width_bound {cSize bSize : ℕ}
    (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    {nBlocks : ℕ} (hb : 1 ≤ nBlocks) (hd : 0 < comp.depth) (hw : cSize + bSize ≤ comp.width) :
    (mdCircuit comp nBlocks).width ≤ comp.width + (nBlocks - 1) * bSize :=
  le_of_eq (width_mdCircuit comp hb hd hw)

/-- **Section 4.2, Eq. (14)**: Asymptotic depth scaling `depth_MD_c = O(depth_c * N_b)`
with explicit constant `3` for `1 ≤ nBlocks` and `1 ≤ comp.depth`. -/
theorem mdCircuit_depth_bound {cSize bSize : ℕ}
    (comp : LayeredThresholdCircuit (cSize + bSize) cSize)
    {nBlocks : ℕ} (hb : 1 ≤ nBlocks) (hd : 1 ≤ comp.depth) :
    (mdCircuit comp nBlocks).depth ≤ 3 * (comp.depth * nBlocks) := by
  rw [depth_mdCircuit]
  have h1 : 1 ≤ comp.depth * nBlocks := Nat.mul_pos hd hb
  omega

/-! ### 3. Toy Keccak Compression Instantiation and Table 3 (Section 4.2 & Appendix C) -/

/-- Toy Keccak compression circuit `f(chain, blk) = trunc_{nSize} (KeccakF(zeroPad(chain ⊕ blk)))`
with `cSize = bSize = nSize` (Section 4.2, lines 369–385):
2 layers for `vecXorCircuit nSize`, 1 layer for `keccakInitLayer l nSize`, and `6 * nRounds`
layers for `keccakFCircuit l nRounds` with its final layer truncated to `nSize` outputs. -/
@[expose]
def mdKeccakCompressionCircuit (l nSize nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    LayeredThresholdCircuit (nSize + nSize) nSize :=
  truncateOutputLayer (fun i : Fin nSize ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnSize⟩)
    ((vecXorCircuit nSize).append (.cons (keccakInitLayer l nSize) (keccakFCircuit l nRounds)))
    (by simp)

/-- `mdKeccakCompressionCircuit` evaluates to the first `nSize` bits of `keccakF l nRounds`
applied to the zero-padded XOR of the chain and block inputs. -/
theorem eval_mdKeccakCompressionCircuit (l nSize nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) (chain blk : BitString nSize) :
    (mdKeccakCompressionCircuit l nSize nRounds hnSize).eval (Fin.append chain blk) =
      fun i : Fin nSize ↦
        keccakF l nRounds
          (fun j : Fin (keccakStateBits l) ↦
            if h : j.val < nSize then chain ⟨j.val, h⟩ ^^ blk ⟨j.val, h⟩ else false)
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnSize⟩ := by
  simp [mdKeccakCompressionCircuit]
  rfl

/-- **Section 4.2 (line 385)**: Depth of the Keccak compression circuit is `3 + 6 * nRounds`
(`9` for `nRounds = 1`, `15` for `nRounds = 2`). -/
@[simp]
theorem depth_mdKeccakCompressionCircuit (l nSize nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    (mdKeccakCompressionCircuit l nSize nRounds hnSize).depth = 3 + 6 * nRounds := by
  simp only [mdKeccakCompressionCircuit, depth_truncateOutputLayer, depth_append,
    depth_vecXorCircuit, depth_cons, depth_keccakFCircuit]
  omega

/-- **Section 4.2 (line 396)**: Width of the Keccak compression circuit is `11 * 25 * 2^l`. -/
theorem width_mdKeccakCompressionCircuit (l nSize nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (mdKeccakCompressionCircuit l nSize nRounds hnSize).width = 11 * keccakStateBits l := by
  have heq :
      (vecXorCircuit nSize).append (.cons (keccakInitLayer l nSize) (keccakFCircuit l nRounds)) =
      (((vecXorCircuit nSize).append
        (LayeredThresholdCircuit.single (keccakInitLayer l nSize))).append
        (keccakFCircuit l (nRounds - 1))).append (keccakRoundCircuit l (nRounds - 1)) := by
    have hsplit : keccakFCircuit l nRounds =
        (keccakFCircuit l (nRounds - 1)).append (keccakRoundCircuit l (nRounds - 1)) := by
      cases nRounds with
      | zero => omega
      | succ m => rfl
    have hcons : LayeredThresholdCircuit.cons (keccakInitLayer l nSize) (keccakFCircuit l nRounds) =
        (LayeredThresholdCircuit.single (keccakInitLayer l nSize)).append
          (keccakFCircuit l nRounds) := rfl
    have hassoc : ∀ {a b c d : ℕ} (x : LayeredThresholdCircuit a b)
        (y : LayeredThresholdCircuit b c) (z : LayeredThresholdCircuit c d),
        (x.append y).append z = x.append (y.append z) := by
      intro a b c d x y z
      induction x with
      | nil _ => rfl
      | cons L rest ih => simp [append, ih]
    rw [hcons, hsplit, ← hassoc, ← hassoc]
  have hround_split : keccakRoundCircuit l (nRounds - 1) =
      ((thetaCircuit l).append ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp))).append
        (iotaCircuit l (nRounds - 1)) := by
    rw [keccakRoundCircuit_eq]
    have hassoc : ∀ {a b c d : ℕ} (x : LayeredThresholdCircuit a b)
        (y : LayeredThresholdCircuit b c) (z : LayeredThresholdCircuit c d),
        (x.append y).append z = x.append (y.append z) := by
      intro a b c d x y z
      induction x with
      | nil _ => rfl
      | cons L rest ih => simp [append, ih]
    exact (hassoc _ _ _).symm
  have hfull :
      (vecXorCircuit nSize).append (.cons (keccakInitLayer l nSize) (keccakFCircuit l nRounds)) =
      ((((vecXorCircuit nSize).append
        (LayeredThresholdCircuit.single (keccakInitLayer l nSize))).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).append
        (iotaCircuit l (nRounds - 1)) := by
    have hassoc : ∀ {a b c d : ℕ} (x : LayeredThresholdCircuit a b)
        (y : LayeredThresholdCircuit b c) (z : LayeredThresholdCircuit c d),
        (x.append y).append z = x.append (y.append z) := by
      intro a b c d x y z
      induction x with
      | nil _ => rfl
      | cons L rest ih => simp [append, ih]
    rw [heq, hround_split, ← hassoc]
  unfold mdKeccakCompressionCircuit
  have hw_pref :
      ((((vecXorCircuit nSize).append
        (LayeredThresholdCircuit.single (keccakInitLayer l nSize))).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).width =
      11 * keccakStateBits l := by
    have hfk : (keccakFCircuit l (nRounds - 1)).width ≤ 11 * keccakStateBits l :=
      width_keccakFCircuit_le l (nRounds - 1)
    have hchi : ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)).width =
        2 * keccakStateBits l :=
      (width_rewireInput (keccakRhoPiSource l) (chiCircuit l) (by simp)).trans (width_chiCircuit l)
    simp only [width_append, width_vecXorCircuit, width_single, width_thetaCircuit, hchi]
    omega
  have h1 : (iotaCircuit l (nRounds - 1)).width ≤
      ((((vecXorCircuit nSize).append
        (LayeredThresholdCircuit.single (keccakInitLayer l nSize))).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).width := by
    rw [hw_pref, width_iotaCircuit]; omega
  have h2 : nSize ≤
      ((((vecXorCircuit nSize).append
        (LayeredThresholdCircuit.single (keccakInitLayer l nSize))).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).width := by
    rw [hw_pref]; omega
  have hres := width_truncateOutputLayer_eq_of_append
    (fun i : Fin nSize ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnSize⟩)
    ((((vecXorCircuit nSize).append
      (LayeredThresholdCircuit.single (keccakInitLayer l nSize))).append
      (keccakFCircuit l (nRounds - 1))).append
      ((thetaCircuit l).append
        ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp))))
    (iotaCircuit l (nRounds - 1)) (by simp) h1 h2
  rw [hw_pref] at hres
  have hcong : ∀ {a b : ℕ} {c₁ c₂ : LayeredThresholdCircuit a b} (hc : c₁ = c₂)
      (h1 : 0 < c₁.depth) (h2 : 0 < c₂.depth) (f : Fin nSize → Fin b),
      (truncateOutputLayer f c₁ h1).width = (truncateOutputLayer f c₂ h2).width := by
    intro a b c₁ c₂ hc h1 h2 f; subst hc; rfl
  rw [hcong hfull (by simp) (by simp) _]
  exact hres

/-- Full Merkle–Damgård circuit instantiated with the Keccak compression function
(Section 4.2 & Table 3). -/
@[expose]
def mdKeccakCircuit (l nSize nBlocks nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    LayeredThresholdCircuit (nBlocks * nSize) nSize :=
  mdCircuit (mdKeccakCompressionCircuit l nSize nRounds hnSize) nBlocks

/-- Exact depth of `mdKeccakCircuit`: `1 + (3 + 6 * nRounds) * nBlocks + 1`. -/
theorem depth_mdKeccakCircuit (l nSize nBlocks nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    (mdKeccakCircuit l nSize nBlocks nRounds hnSize).depth =
      1 + (3 + 6 * nRounds) * nBlocks + 1 := by
  simp [mdKeccakCircuit, depth_mdCircuit]

/-- Exact width of `mdKeccakCircuit`: `11 * 25 * 2^l + (nBlocks - 1) * nSize`. -/
theorem width_mdKeccakCircuit (l nSize nBlocks nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    (mdKeccakCircuit l nSize nBlocks nRounds hnSize).width =
      11 * keccakStateBits l + (nBlocks - 1) * nSize := by
  unfold mdKeccakCircuit
  have hw := width_mdKeccakCompressionCircuit l nSize nRounds hnSize hn
  rw [width_mdCircuit _ hb (by simp) (by rw [hw]; omega), hw]

/-- **Table 3 verification (`tab:md-sequential-formula-check`, Appendix C lines 827–858)**:
all 32 tested `(log w, nSize, nBlocks, nRounds)` configurations match `depth_mdKeccakCircuit`
and `width_mdKeccakCircuit` identically. -/
theorem md_table3_verified :
    (∀ l ∈ [1, 2], ∀ nSize ∈ [4, 8], ∀ nBlocks ∈ [1, 2, 3, 4], ∀ nRounds ∈ [1, 2],
      1 + (3 + 6 * nRounds) * nBlocks + 1 =
        (if nRounds = 1 then 2 + 9 * nBlocks else 2 + 15 * nBlocks) ∧
      11 * keccakStateBits l + (nBlocks - 1) * nSize =
        (if l = 1 then 550 else 1100) + (nBlocks - 1) * nSize) ∧
    (mdKeccakCircuit 1 4 1 1 (by decide)).depth = 11 ∧
    (mdKeccakCircuit 1 4 1 1 (by decide)).width = 550 ∧
    (mdKeccakCircuit 1 4 2 1 (by decide)).depth = 20 ∧
    (mdKeccakCircuit 1 4 2 1 (by decide)).width = 554 ∧
    (mdKeccakCircuit 1 4 4 2 (by decide)).depth = 62 ∧
    (mdKeccakCircuit 1 4 4 2 (by decide)).width = 562 ∧
    (mdKeccakCircuit 1 8 4 2 (by decide)).depth = 62 ∧
    (mdKeccakCircuit 1 8 4 2 (by decide)).width = 574 ∧
    (mdKeccakCircuit 2 4 4 1 (by decide)).depth = 38 ∧
    (mdKeccakCircuit 2 4 4 1 (by decide)).width = 1112 ∧
    (mdKeccakCircuit 2 8 4 2 (by decide)).depth = 62 ∧
    (mdKeccakCircuit 2 8 4 2 (by decide)).width = 1124 := by
  simp only [depth_mdKeccakCircuit]
  have h1 := width_mdKeccakCircuit 1 4 1 1 (by decide) (by decide) (by decide)
  have h2 := width_mdKeccakCircuit 1 4 2 1 (by decide) (by decide) (by decide)
  have h3 := width_mdKeccakCircuit 1 4 4 2 (by decide) (by decide) (by decide)
  have h4 := width_mdKeccakCircuit 1 8 4 2 (by decide) (by decide) (by decide)
  have h5 := width_mdKeccakCircuit 2 4 4 1 (by decide) (by decide) (by decide)
  have h6 := width_mdKeccakCircuit 2 8 4 2 (by decide) (by decide) (by decide)
  rw [h1, h2, h3, h4, h5, h6]
  decide

end Papers.arxiv_2606_29389
