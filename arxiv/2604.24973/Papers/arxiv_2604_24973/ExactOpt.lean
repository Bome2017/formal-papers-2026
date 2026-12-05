module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Martin Steinbach, Bence
   Temesi, Andreea-Iulia Lefterovici, Antonio F. Rotundo, "Approximate Sparse State Preparation
   with the Grover-Rudolph Algorithm", arXiv:2604.24973, https://arxiv.org/abs/2604.24973.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24973.Circuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Merging Optimization and Control Stripping

Formalization of Section 2.2 and Section 3 (*Exact Optimization*) of
*Approximate Sparse State Preparation with the Grover--Rudolph Algorithm* (`arXiv:2604.24973`).

## Main definitions

* `Papers.arxiv_2604_24973.singleRotationCnotCount`, `Papers.arxiv_2604_24973.ucrCnotCount`,
  `Papers.arxiv_2604_24973.hybridLayerCnotCount`: single-rotation and uniformly controlled
  rotation (UCR) CNOT cost models (`main.tex:408-422`).
* `Papers.arxiv_2604_24973.exampleSparseState`: the 3-qubit state
  `a|001⟩ + b|011⟩ + c|100⟩` (`eq:ex_state`, `main.tex:225-227`).

## Main results

* `Papers.arxiv_2604_24973.layerCircuit_neighbor_merge_matrix`: merging two neighboring
  equal-angle controlled rotations leaves the layer unitary strictly unchanged
  (`main.tex:253, 361`).
* `Papers.arxiv_2604_24973.exact_control_stripping_preserves_state`: stripping a control whose
  flipped sibling `x'` satisfies `S_k ∩ B(x') = ∅` (`eq:support`) preserves the prepared quantum
  state (`main.tex:384-402`).
* `Papers.arxiv_2604_24973.strippable_after_neighbor_merge_iff`: a neighbor merge cannot create
  a new control-stripping opportunity that was not already available before the merge
  (`main.tex:424-435`).
* `Papers.arxiv_2604_24973.singleRotationCnotCount_strip_lt`,
  `Papers.arxiv_2604_24973.singleRotationCnotCount_neighbor_merge_lt`: both exact moves
  strictly decrease the single-rotation CNOT count.
* `Papers.arxiv_2604_24973.example_stripping_sparse_state`,
  `Papers.arxiv_2604_24973.example_sequential_stripping_necessity`: formalizations of the
  worked stripping examples (`main.tex:366-373, 437-447`).
-/

public section

namespace Papers.arxiv_2604_24973

open Finset Matrix Real

/-! ### Exact neighboring merges -/

/-- Merging two neighboring equal-angle gates `(x, θ)` and `(y, θ)` into `(x.strip j, θ)` leaves
the layer's effective rotation angle pointwise identical (`main.tex:253, 361`). -/
theorem layerEffectiveAngle_neighbor_merge {k : ℕ} {x y : ControlPattern k} {j : Fin k}
    (hnb : x.IsNeighbor y j) (θ : ℝ) (rest : List (ControlPattern k × ℝ)) :
    layerEffectiveAngle ((x.strip j, θ) :: rest) =
      layerEffectiveAngle ((x, θ) :: (y, θ) :: rest) := by
  funext s
  rcases consistentBitstrings_neighbor_merge hnb with ⟨hunion, hdisj⟩
  simp only [layerEffectiveAngle_cons, hunion, Finset.mem_union]
  by_cases hx : s ∈ consistentBitstrings x
  · have hy : s ∉ consistentBitstrings y := Finset.disjoint_left.mp hdisj hx
    simp [hx, hy]
  · by_cases hy : s ∈ consistentBitstrings y <;> simp [hx, hy]

/-- **Exactness of neighboring merges** (`main.tex:253, 361`): replacing two neighboring
equal-angle gates at layer `k` by their merged gate preserves the layer unitary identically. -/
theorem layerCircuit_neighbor_merge_matrix {n : ℕ} (k : Fin n)
    {x y : ControlPattern k.1} {j : Fin k.1} (hnb : x.IsNeighbor y j) (θ : ℝ)
    (rest : List (ControlPattern k.1 × ℝ)) :
    Cslib.Quantum.Circuit.matrix (layerCircuit k ((x.strip j, θ) :: rest)) =
      Cslib.Quantum.Circuit.matrix (layerCircuit k ((x, θ) :: (y, θ) :: rest)) := by
  rw [layerCircuit_matrix, layerCircuit_matrix, layerEffectiveAngle_neighbor_merge hnb]

/-- In any layered circuit, performing an exact neighboring merge at layer `k₀` leaves the full
circuit unitary unchanged. -/
theorem layeredCircuit_neighbor_merge_matrix {n : ℕ} (k₀ : Fin n)
    (layers : ∀ k : Fin n, List (ControlPattern k.1 × ℝ))
    {x y : ControlPattern k₀.1} {j : Fin k₀.1} (hnb : x.IsNeighbor y j) (θ : ℝ)
    (rest : List (ControlPattern k₀.1 × ℝ))
    (hk₀ : layers k₀ = (x, θ) :: (y, θ) :: rest) :
    Cslib.Quantum.Circuit.matrix
        (layeredCircuit (Function.update layers k₀ ((x.strip j, θ) :: rest))) =
      Cslib.Quantum.Circuit.matrix (layeredCircuit layers) := by
  apply layeredCircuit_matrix_eq_of_effective_eq
  intro k
  by_cases hkk : k = k₀
  · subst hkk
    simp only [Function.update_self, hk₀]
    exact layerEffectiveAngle_neighbor_merge hnb θ rest
  · simp [Function.update_of_ne hkk]

/-! ### Exact control stripping (`eq:support`) -/

/-- If two angle assignments at layer `k` agree on every prefix where the entering state `α` has
nonzero amplitude, then their layer unitaries produce the exact same state (`main.tex:396-401`). -/
theorem eval_layerUnitary_eq_of_agree_on_support {n k : ℕ} (hk : k + 1 ≤ n)
    (α : (Fin k → Bool) → ℝ) (θ₁ θ₂ : (Fin k → Bool) → ℝ)
    (hagree : ∀ s : Fin k → Bool, α s ≠ 0 → θ₁ s = θ₂ s) :
    Cslib.Quantum.unitaryEquiv (layerUnitary ⟨k, hk⟩ θ₁)
      (realState fun b : Fin n → Bool ↦
        if ∀ j : Fin n, k ≤ j.1 → b j = false then α (prefixBits b k (Nat.le_of_succ_le hk))
        else 0) =
    Cslib.Quantum.unitaryEquiv (layerUnitary ⟨k, hk⟩ θ₂)
      (realState fun b : Fin n → Bool ↦
        if ∀ j : Fin n, k ≤ j.1 → b j = false then α (prefixBits b k (Nat.le_of_succ_le hk))
        else 0) := by
  rw [eval_layerUnitary_padded, eval_layerUnitary_padded]
  congr 1
  funext b
  split_ifs with htail
  · by_cases hα : α (prefixBits b k (Nat.le_of_succ_le hk)) = 0
    · simp [hα]
    · rw [hagree _ hα]
  · rfl

/-- If two angle tables `Θ₁` and `Θ₂` agree on all layers except `k₀`, and at layer `k₀` agree on
all prefixes with nonzero entering amplitude `preparedAmp Θ₁ k₀`, then both circuits prepare the
exact same final `n`-qubit state. -/
theorem groverRudolphCircuit_run_eq_of_layer_agree_on_support {n : ℕ} (k₀ : Fin n)
    (Θ₁ Θ₂ : AngleTable n)
    (hother : ∀ j : Fin n, j ≠ k₀ → Θ₁ j = Θ₂ j)
    (hagree : ∀ s : Fin k₀ → Bool, preparedAmp Θ₁ k₀.1 k₀.2.le s ≠ 0 → Θ₁ k₀ s = Θ₂ k₀ s) :
    (groverRudolphCircuit Θ₂).run (fun _ ↦ false) =
      (groverRudolphCircuit Θ₁).run (fun _ ↦ false) := by
  rw [groverRudolphCircuit_run_zero, groverRudolphCircuit_run_zero]
  congr 1
  funext b
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n) (s : Fin m → Bool),
      preparedAmp Θ₂ m hm s = preparedAmp Θ₁ m hm s := by
    intro m
    induction m with
    | zero =>
      intro _ s; rw [preparedAmp_zero, preparedAmp_zero]
    | succ m ih =>
      intro hm s
      rw [← snoc_prefixBits s, preparedAmp_snoc, preparedAmp_snoc, ih (Nat.le_of_succ_le hm)]
      by_cases hmk : (⟨m, hm⟩ : Fin n) = k₀
      · by_cases hzero :
            preparedAmp Θ₁ m (Nat.le_of_succ_le hm) (prefixBits s m (Nat.le_succ m)) = 0
        · simp [hzero]
        · have heq : Θ₂ ⟨m, hm⟩ (prefixBits s m (Nat.le_succ m)) =
              Θ₁ ⟨m, hm⟩ (prefixBits s m (Nat.le_succ m)) := by
            rcases k₀ with ⟨k₀v, hk₀⟩
            have hmv : m = k₀v := congrArg Fin.val hmk
            subst hmv
            exact (hagree (prefixBits s m (Nat.le_succ m)) hzero).symm
          rw [heq]
      · rw [hother ⟨m, hm⟩ hmk]
  exact hprefix n le_rfl b

/-- **Exactness of control stripping** (`eq:support`, `main.tex:384-402`):
if `x ∈ {0, 1, e}^k` has a non-empty control at `j` whose complementary pattern `x' = x.flipAt j`
lies on an unreachable branch (`S_k ∩ B(x') = ∅`), then replacing the gate `(x, θ)` by the
stripped gate `(x.strip j, θ)` in layer `k` leaves the prepared quantum state unchanged. -/
theorem exact_control_stripping_preserves_state {n : ℕ} (k₀ : Fin n)
    {ψ : (Fin n → Bool) → ℝ} (hnorm : ∑ b, ψ b ^ 2 = 1)
    (layers : ∀ k : Fin n, List (ControlPattern k.1 × ℝ))
    (hpre : ∀ k : Fin n, k.1 < k₀.1 → ∀ s ∈ supportPrefixes ψ k.1 k.2.le,
      layerEffectiveAngle (layers k) s = baselineAngle ψ k s)
    {x : ControlPattern k₀.1} {j : Fin k₀.1} (hxj : x j ≠ .empty) (θ : ℝ)
    (rest : List (ControlPattern k₀.1 × ℝ))
    (hk₀ : layers k₀ = (x, θ) :: rest)
    (hsupp : Disjoint (supportPrefixes ψ k₀.1 k₀.2.le) (consistentBitstrings (x.flipAt j))) :
    (layeredCircuit (Function.update layers k₀ ((x.strip j, θ) :: rest))).run (fun _ ↦ false) =
      (layeredCircuit layers).run (fun _ ↦ false) := by
  let Θ₁ : AngleTable n := fun k ↦ layerEffectiveAngle (layers k)
  let layers' := Function.update layers k₀ ((x.strip j, θ) :: rest)
  let Θ₂ : AngleTable n := fun k ↦ layerEffectiveAngle (layers' k)
  have hm₁ : Cslib.Quantum.Circuit.matrix (layeredCircuit layers) =
      Cslib.Quantum.Circuit.matrix (groverRudolphCircuit Θ₁) :=
    layeredCircuit_matrix_eq_groverRudolph layers Θ₁ (fun _ ↦ rfl)
  have hm₂ : Cslib.Quantum.Circuit.matrix (layeredCircuit layers') =
      Cslib.Quantum.Circuit.matrix (groverRudolphCircuit Θ₂) :=
    layeredCircuit_matrix_eq_groverRudolph layers' Θ₂ (fun _ ↦ rfl)
  change Cslib.Quantum.unitaryEquiv (Cslib.Quantum.Circuit.matrix (layeredCircuit layers')) _ =
    Cslib.Quantum.unitaryEquiv (Cslib.Quantum.Circuit.matrix (layeredCircuit layers)) _
  rw [hm₁, hm₂]
  change (groverRudolphCircuit Θ₂).run (fun _ ↦ false) =
    (groverRudolphCircuit Θ₁).run (fun _ ↦ false)
  have hpre_amp : ∀ (m : ℕ) (hm : m ≤ k₀.1) (s : Fin m → Bool),
      preparedAmp Θ₁ m (le_trans hm k₀.2.le) s = coarseAmp ψ m (le_trans hm k₀.2.le) s := by
    intro m
    induction m with
    | zero =>
      intro _ s
      rw [preparedAmp_zero, coarseAmp_zero hnorm]
    | succ m ih =>
      intro hm s
      have hm_lt : m < n := lt_of_lt_of_le hm k₀.2.le
      rw [← snoc_prefixBits s, preparedAmp_snoc, ih (Nat.le_of_succ_le hm)]
      by_cases hc : coarseAmp ψ m (Nat.le_of_succ_le hm_lt) (prefixBits s m (Nat.le_succ m)) = 0
      · have hrhs := coarseAmp_mul_branchFactor ψ hm_lt (prefixBits s m (Nat.le_succ m))
          (s (Fin.last m))
        rw [hc, zero_mul] at hrhs ⊢
        exact hrhs
      · have hmem : prefixBits s m (Nat.le_succ m) ∈
            supportPrefixes ψ m (Nat.le_of_succ_le hm_lt) :=
          mem_supportPrefixes.mpr hc
        have hang : Θ₁ ⟨m, hm_lt⟩ (prefixBits s m (Nat.le_succ m)) =
            baselineAngle ψ ⟨m, hm_lt⟩ (prefixBits s m (Nat.le_succ m)) :=
          hpre ⟨m, hm_lt⟩ hm _ hmem
        rw [hang]
        exact coarseAmp_mul_branchFactor ψ hm_lt (prefixBits s m (Nat.le_succ m)) (s (Fin.last m))
  apply groverRudolphCircuit_run_eq_of_layer_agree_on_support k₀ Θ₁ Θ₂
  · intro k hk
    simp [Θ₁, Θ₂, layers', Function.update_of_ne hk]
  · intro s hs
    have hamp_eq : preparedAmp Θ₁ k₀.1 k₀.2.le s = coarseAmp ψ k₀.1 k₀.2.le s :=
      hpre_amp k₀.1 le_rfl s
    have hs_mem : s ∈ supportPrefixes ψ k₀.1 k₀.2.le := by
      rw [mem_supportPrefixes, ← hamp_eq]
      exact hs
    have hs_not_flip : s ∉ consistentBitstrings (x.flipAt j) :=
      Finset.disjoint_left.mp hsupp hs_mem
    have hiff : s ∈ consistentBitstrings (x.strip j) ↔ s ∈ consistentBitstrings x := by
      rw [consistentBitstrings_strip hxj, Finset.mem_union]
      simp [hs_not_flip]
    simp only [Θ₁, Θ₂, layers', Function.update_self, hk₀, layerEffectiveAngle_cons, hiff]

/-! ### Non-reiteration theorem (pair merges cannot create new stripping opportunities) -/

/-- If `x` and `y` are neighbors at position `j` merged into `z = x.strip j`, then for any other
non-empty control position `i ≠ j`, the complementary region `B(z.flipAt i)` is the union
`B(x.flipAt i) ∪ B(y.flipAt i)` (`main.tex:431-433`). -/
theorem consistentBitstrings_flipAt_strip {k : ℕ} {x y : ControlPattern k} {i j : Fin k}
    (hnb : x.IsNeighbor y j) (hij : i ≠ j) :
    consistentBitstrings ((x.strip j).flipAt i) =
      consistentBitstrings (x.flipAt i) ∪ consistentBitstrings (y.flipAt i) := by
  have hnb_flip : (x.flipAt i).IsNeighbor (y.flipAt i) j := by
    rw [ControlPattern.isNeighbor_iff] at hnb ⊢
    rcases hnb with ⟨hxj, rfl⟩
    refine ⟨by rw [ControlPattern.flipAt_apply, Function.update_of_ne hij.symm]; exact hxj, ?_⟩
    funext t
    by_cases hti : t = i
    · subst hti
      simp only [ControlPattern.flipAt_apply, Function.update_of_ne hij, Function.update_self]
    · by_cases htj : t = j
      · subst htj
        simp only [ControlPattern.flipAt_apply, Function.update_of_ne hij.symm,
          Function.update_self]
      · simp only [ControlPattern.flipAt_apply, Function.update_of_ne hti,
          Function.update_of_ne htj]
  have hcomm : (x.flipAt i).strip j = (x.strip j).flipAt i := by
    funext t
    by_cases hti : t = i
    · subst hti
      simp only [ControlPattern.strip_apply, ControlPattern.flipAt_apply, Function.update_of_ne hij,
        Function.update_self]
    · by_cases htj : t = j
      · subst htj
        simp only [ControlPattern.strip_apply, ControlPattern.flipAt_apply,
          Function.update_of_ne hij.symm, Function.update_self]
      · simp only [ControlPattern.strip_apply, ControlPattern.flipAt_apply,
          Function.update_of_ne hti, Function.update_of_ne htj]
  rw [← hcomm]
  exact (consistentBitstrings_neighbor_merge hnb_flip).1

/-- **Non-reiteration theorem** (`main.tex:424-435`): a neighboring merge of `x` and `y` into
`z = x.strip j` can never create a new control-stripping opportunity at any `i ≠ j`; `z` is
strippable at `i` with respect to support `S` if and only if both `x` and `y` were already
strippable at `i`. -/
theorem strippable_after_neighbor_merge_iff {k : ℕ} (S : Finset (Fin k → Bool))
    {x y : ControlPattern k} {i j : Fin k} (hnb : x.IsNeighbor y j) (hij : i ≠ j) :
    Disjoint S (consistentBitstrings ((x.strip j).flipAt i)) ↔
      Disjoint S (consistentBitstrings (x.flipAt i)) ∧
        Disjoint S (consistentBitstrings (y.flipAt i)) := by
  rw [consistentBitstrings_flipAt_strip hnb hij, Finset.disjoint_union_right]

/-! ### CNOT cost model and hybrid UCR selection (`main.tex:408-422`) -/

/-- Number of CNOT gates required to decompose a single rotation with `c` controls
(`main.tex:414-421`, following Vale et al. 2023): `0` for `c = 0`, `2` for `c = 1`, and
`16 * c - 24` for `c > 1`. -/
def singleRotationCnotCount (c : ℕ) : ℕ :=
  if c = 0 then 0 else if c = 1 then 2 else 16 * c - 24

/-- Number of CNOT gates for a uniformly controlled rotation `UCR^{(k)}` on `k` controls: `2^k`
(`main.tex:221, 409-410`). -/
def ucrCnotCount (k : ℕ) : ℕ :=
  2 ^ k

/-- Total single-rotation CNOT count for a layer gate list. -/
def layerSingleCnotCount {k : ℕ} (gs : List (ControlPattern k × ℝ)) : ℕ :=
  (gs.map fun g ↦ singleRotationCnotCount g.1.numControls).sum

/-- Hybrid layer CNOT count selecting the cheaper of single-rotation decomposition and `UCR^{(k)}`
(`main.tex:408-410`). -/
def hybridLayerCnotCount {k : ℕ} (gs : List (ControlPattern k × ℝ)) : ℕ :=
  min (layerSingleCnotCount gs) (ucrCnotCount k)

theorem singleRotationCnotCount_strictMono : StrictMono singleRotationCnotCount := by
  intro a b hab
  unfold singleRotationCnotCount
  split_ifs <;> omega

/-- Stripping any non-empty control strictly decreases `singleRotationCnotCount`. -/
theorem singleRotationCnotCount_strip_lt {k : ℕ} {x : ControlPattern k} {j : Fin k}
    (hxj : x j ≠ .empty) :
    singleRotationCnotCount (x.strip j).numControls < singleRotationCnotCount x.numControls := by
  apply singleRotationCnotCount_strictMono
  have := x.numControls_strip hxj
  omega

/-- Merging two neighboring gates strictly decreases the total single-rotation CNOT count. -/
theorem singleRotationCnotCount_neighbor_merge_lt {k : ℕ} {x y : ControlPattern k} {j : Fin k}
    (hnb : x.IsNeighbor y j) :
    singleRotationCnotCount (x.strip j).numControls <
      singleRotationCnotCount x.numControls + singleRotationCnotCount y.numControls := by
  have hlt := singleRotationCnotCount_strip_lt (ControlPattern.isNeighbor_iff.mp hnb).1
  omega

theorem hybridLayerCnotCount_le_ucr {k : ℕ} (gs : List (ControlPattern k × ℝ)) :
    hybridLayerCnotCount gs ≤ ucrCnotCount k :=
  Nat.min_le_right _ _

theorem hybridLayerCnotCount_le_single {k : ℕ} (gs : List (ControlPattern k × ℝ)) :
    hybridLayerCnotCount gs ≤ layerSingleCnotCount gs :=
  Nat.min_le_left _ _

/-! ### Worked examples from Sections 2.2 and 3 -/

/-- Example from Fig. 3 (`main.tex:255-257`): control patterns `11` and `10` are neighbors at
position `1`, merging to `1e` with `B(1e) = {10, 11}`. -/
theorem example_merging_11_10 :
    let x11 : ControlPattern 2 := ![.one, .one]
    let x10 : ControlPattern 2 := ![.one, .zero]
    let x1e : ControlPattern 2 := ![.one, .empty]
    x11.IsNeighbor x10 1 ∧ x11.strip 1 = x1e ∧
      consistentBitstrings x1e = {![true, false], ![true, true]} := by
  refine ⟨ControlPattern.isNeighbor_iff.mpr ⟨by decide, ?_⟩, ?_, ?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · decide

/-- Example (`main.tex:382`): `B(0e) = {00, 01}` and `|B(0e)| = 2`. -/
theorem example_consistentBitstrings_0e :
    let x0e : ControlPattern 2 := ![.zero, .empty]
    consistentBitstrings x0e = {![false, false], ![false, true]} ∧
      (consistentBitstrings x0e).card = 2 := by
  decide

/-- The 3-qubit sparse example state `|ψ⟩ = a|001⟩ + b|011⟩ + c|100⟩` (`eq:ex_state`,
`main.tex:225-227`). -/
def exampleSparseState (a b c : ℝ) : (Fin 3 → Bool) → ℝ :=
  fun s ↦
    if s = ![false, false, true] then a
    else if s = ![false, true, true] then b
    else if s = ![true, false, false] then c
    else 0

theorem exampleSparseState_apply (a b c : ℝ) (s : Fin 3 → Bool) :
    exampleSparseState a b c s =
      if s = ![false, false, true] then a
      else if s = ![false, true, true] then b
      else if s = ![true, false, false] then c
      else 0 := by
  rfl

/-- **Example (Stripping)** (`main.tex:366-373`, Fig. 2): for `|ψ⟩ = a|001⟩ + b|011⟩ + c|100⟩`
with `a, b, c ≥ 0`, the coarse-grained state at depth `2` has amplitudes
`ψ^{(2)}_{00} = a`, `ψ^{(2)}_{01} = b`, `ψ^{(2)}_{10} = c`, `ψ^{(2)}_{11} = 0`, so `11 ∉ S_2`
and stripping `01` to `e1` satisfies `S_2 ∩ B(11) = ∅`. -/
theorem example_stripping_sparse_state {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let ψ := exampleSparseState a b c
    let x01 : ControlPattern 2 := ![.zero, .one]
    let xe1 : ControlPattern 2 := ![.empty, .one]
    let x11 : ControlPattern 2 := ![.one, .one]
    coarseAmp ψ 2 (by omega) ![false, false] = a ∧
    coarseAmp ψ 2 (by omega) ![false, true] = b ∧
    coarseAmp ψ 2 (by omega) ![true, false] = c ∧
    coarseAmp ψ 2 (by omega) ![true, true] = 0 ∧
    x01.strip 0 = xe1 ∧
    x01.flipAt 0 = x11 ∧
    Disjoint (supportPrefixes ψ 2 (by omega)) (consistentBitstrings x11) := by
  intro ψ x01 xe1 x11
  have hnn : ∀ s : Fin 3 → Bool, 0 ≤ ψ s := by
    intro s
    unfold ψ exampleSparseState
    split_ifs <;> linarith
  have hrec2 : ∀ (b₀ b₁ : Bool),
      coarseAmp ψ 2 (by omega) ![b₀, b₁] =
        Real.sqrt (ψ ![b₀, b₁, false] ^ 2 + ψ ![b₀, b₁, true] ^ 2) := by
    intro b₀ b₁
    rw [coarseAmp_rec ψ (by omega) ![b₀, b₁], coarseAmp_full hnn, coarseAmp_full hnn]
    have hf : Fin.snoc ![b₀, b₁] false = ![b₀, b₁, false] := by funext i; fin_cases i <;> rfl
    have ht : Fin.snoc ![b₀, b₁] true = ![b₀, b₁, true] := by funext i; fin_cases i <;> rfl
    rw [hf, ht]
  have h00 : coarseAmp ψ 2 (by omega) ![false, false] = a := by
    rw [hrec2]
    simp [ψ, exampleSparseState, Real.sqrt_sq ha]
  have h01 : coarseAmp ψ 2 (by omega) ![false, true] = b := by
    rw [hrec2]
    simp [ψ, exampleSparseState, Real.sqrt_sq hb]
  have h10 : coarseAmp ψ 2 (by omega) ![true, false] = c := by
    rw [hrec2]
    simp [ψ, exampleSparseState, Real.sqrt_sq hc]
  have h11 : coarseAmp ψ 2 (by omega) ![true, true] = 0 := by
    rw [hrec2]
    simp [ψ, exampleSparseState]
  refine ⟨h00, h01, h10, h11, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · rw [Finset.disjoint_left]
    intro s hs hx11
    have hseq : s = ![true, true] := by
      have hcons := mem_consistentBitstrings.mp hx11
      funext i
      fin_cases i
      · exact hcons 0 (by decide)
      · exact hcons 1 (by decide)
    rw [mem_supportPrefixes, hseq] at hs
    exact hs h11

/-- **Sequential stripping necessity** (`main.tex:437-447`): for `x = 001` and support
`S_3 = {001, 111}`, both `z₁ = e01` (`B(z₁) = {001, 101}`) and `z₂ = 0e1` (`B(z₂) = {001, 011}`)
have empty support on their respective flipped siblings `101` and `011`, yet simultaneously
stripping both controls yields `z = ee1` with `B(ee1) = {001, 011, 101, 111}`, which collides with
the reachable branch `111 ∈ S_3 \ B(001)`. -/
theorem example_sequential_stripping_necessity :
    let x : ControlPattern 3 := ![.zero, .zero, .one]
    let z₁ : ControlPattern 3 := x.strip 0
    let z₂ : ControlPattern 3 := x.strip 1
    let zBoth : ControlPattern 3 := (x.strip 0).strip 1
    let S : Finset (Fin 3 → Bool) := {![false, false, true], ![true, true, true]}
    consistentBitstrings z₁ = {![false, false, true], ![true, false, true]} ∧
    consistentBitstrings z₂ = {![false, false, true], ![false, true, true]} ∧
    consistentBitstrings zBoth =
      {![false, false, true], ![false, true, true], ![true, false, true], ![true, true, true]} ∧
    Disjoint S (consistentBitstrings (x.flipAt 0)) ∧
    Disjoint S (consistentBitstrings (x.flipAt 1)) ∧
    ¬Disjoint S (consistentBitstrings zBoth \ consistentBitstrings x) := by
  decide

end Papers.arxiv_2604_24973
