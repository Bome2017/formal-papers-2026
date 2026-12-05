module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyesung Ji, Hyunah Yu, Jongmin Kim, Wonseok
   Choi, G. Edward Suh, Jung Ho Ahn, "GPIR: Enabling Practical Private Information Retrieval
   with GPUs", arXiv:2604.04696, https://arxiv.org/abs/2604.04696, DOI:
   https://doi.org/10.1145/3797905.3807844. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04696.RowSel
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ColTor Binary Tournament, Multi-GPU Sharding, and Stage-Aware Hybrid Execution

Formalizes the recursive binary column tournament (`ColTor`), end-to-end three-phase
OnionPIRv2 algebraic correctness, multi-GPU database sharding with response aggregation,
batch-parallel ExpandQuery with all-gather, and stage-aware hybrid kernel scheduling from
`arXiv:2604.04696` (Section 2.2 `main.tex:255-285`, Section 2.5 `main.tex:349`, Section 3.2
`main.tex:467-471`, Section 4.4 `main.tex:595-612`, Section 6 `main.tex:713-759`, and
Section 7.4–7.5 `main.tex:832,860`) under standard Lean axioms.

## Main definitions

- `cmux` / `colTor` / `bitSelectors`: ring-level homomorphic multiplexer and recursive
  `h`-stage binary tournament (`main.tex:277-285`).
- `dbShard` / `shardedColTor`: `D₁`-axis database sharding across `2 ^ g` GPUs with local
  `r`-stage ColTor and top `g`-stage response aggregation (`main.tex:739-748`).
- `allGatherExpandQuery`: batch-parallel ExpandQuery across `nGPU` GPUs followed by all-gather
  (`main.tex:749-758`).
- `KernelGranularity` / `expandQueryWorkingSet` / `colTorWorkingSet` / `selectKernel`: static
  L2-capacity stage-aware hybrid kernel selector (`main.tex:595-612`).

## Main results

- `colTor_bitSelect`: exact binary tournament selection `colTor h (bitSelectors R h j*) v = v j*`.
- `onionPIRv2_endToEnd_correct`: full three-phase ExpandQuery + RowSel + ColTor retrieval of
  `DB i* j*` (`main.tex:244-285`).
- `shardedColTor_eq_colTor` / `multiGPU_shardedPIR_eq_singleGPU`: exact algebraic equivalence
  of multi-GPU `D₁`-sharded execution and single-GPU execution (`main.tex:739-748`).
- `allGatherExpandQuery_eq_redundant`: exact equivalence of batch-parallel ExpandQuery +
  all-gather and redundant per-GPU expansion (`main.tex:749-758`).
- `multiGPU_volume_and_capacity_identities`: exact sharded capacity, all-gather byte volume
  (1 GiB at `batch = 32, D₀ = 256`), ColTor transient working set (5 GiB), and ExpandQuery
  ciphertext budget (`main.tex:349,467-469,740,754-756,860`).
- `expandQuery_single_transition_boundary` / `colTor_selectKernel_antitone`: unique static
  L2 transition boundary separating operation-level and stage-level kernels (`main.tex:610-611`).
- `expandQuery_boundary_mono_capL2` / `expandQuery_boundary_antitone_batch`: monotonicity of
  the transition boundary in L2 cache capacity and batch size (`main.tex:552,832`).
-/

public section

namespace Papers.arxiv_2604_04696

/-! ### ColTor Binary Tournament and End-to-End 3-Phase OnionPIRv2 Correctness -/

section ColTor

/-- Homomorphic multiplexer (`cmux`) step over a commutative ring `R`:
`cmux sel a b = a + sel * (b - a)`, returning `a` when `sel = 0` and `b` when `sel = 1`. -/
def cmux {R : Type*} [CommRing R] (sel a b : R) : R :=
  a + sel * (b - a)

/-- Selector `0` chooses the left input. -/
@[simp] theorem cmux_zero {R : Type*} [CommRing R] (a b : R) : cmux (0 : R) a b = a := by
  simp only [cmux, zero_mul, add_zero]

/-- Selector `1` chooses the right input. -/
@[simp] theorem cmux_one {R : Type*} [CommRing R] (a b : R) : cmux (1 : R) a b = b := by
  simp only [cmux, one_mul, add_sub_cancel]

/-- Recursive `h`-stage ColTor binary tournament (`main.tex:277-285`): at each stage, adjacent
entries `(2 * i, 2 * i + 1)` are combined via `cmux (s 0)` and passed to the remaining
`h`-stage tournament. -/
def colTor {R : Type*} [CommRing R] : (h : ℕ) → (Fin h → R) → (Fin (2 ^ h) → R) → R
  | 0, _, v => v ⟨0, by decide⟩
  | h + 1, s, v =>
    colTor h (fun t ↦ s t.succ) fun i ↦
      cmux (s 0)
        (v ⟨2 * i.val, by have := i.isLt; rw [pow_succ'] at *; omega⟩)
        (v ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ'] at *; omega⟩)

/-- Binary bit selector vector in `R` encoding column index `j : Fin (2 ^ h)` (LSB first). -/
def bitSelectors (R : Type*) [CommRing R] (h : ℕ) (j : Fin (2 ^ h)) (t : Fin h) : R :=
  if Nat.testBit j.val t.val then 1 else 0

/-- **ColTor Exact Column Selection (`main.tex:277-285`)**: over any commutative ring `R`
(including `Cslib.Negacyclic (ZMod Q) N`), running the `h`-stage binary tournament with the
binary bit selectors of `jStar : Fin (2 ^ h)` retrieves `v jStar` identically. -/
theorem colTor_bitSelect {R : Type*} [CommRing R] :
    ∀ (h : ℕ) (jStar : Fin (2 ^ h)) (v : Fin (2 ^ h) → R),
      colTor h (bitSelectors R h jStar) v = v jStar
  | 0, jStar, v => by
    have hj : jStar = ⟨0, by decide⟩ := Fin.ext (by have := jStar.isLt; omega)
    rw [hj]
    rfl
  | h + 1, jStar, v => by
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := pow_succ' 2 h
    have hhalf_lt : jStar.val / 2 < 2 ^ h := by
      have := jStar.isLt
      omega
    let jHalf : Fin (2 ^ h) := ⟨jStar.val / 2, hhalf_lt⟩
    have hsel_tail :
        (fun t : Fin h ↦ bitSelectors R (h + 1) jStar t.succ) = bitSelectors R h jHalf := by
      funext t
      simp only [bitSelectors, Fin.val_succ, jHalf, Nat.testBit_succ]
    simp only [colTor, hsel_tail]
    rw [colTor_bitSelect h jHalf]
    simp only [bitSelectors, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one jStar.val with hmod | hmod
    · have hidx : (⟨2 * jHalf.val, by have := jHalf.isLt; omega⟩ :
          Fin (2 ^ (h + 1))) = jStar := Fin.ext (by simp only [jHalf]; omega)
      simp only [hmod, show decide (0 = 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        cmux_zero, hidx]
    · have hidx : (⟨2 * jHalf.val + 1, by have := jHalf.isLt; omega⟩ :
          Fin (2 ^ (h + 1))) = jStar := Fin.ext (by simp only [jHalf]; omega)
      simp only [hmod, decide_true, ↓reduceIte, cmux_one, hidx]

/-- **End-to-End 3-Phase OnionPIRv2 Algebraic Correctness (`main.tex:244-285`)**:
given a `D₀ × 2^h` database `DB` over any commutative ring `A` (such as
`Cslib.Negacyclic (ZMod Q) N`), one-hot expanded query ciphertexts for row `iStar`, RowSel
matrix-vector selection, and `h`-stage ColTor with binary column selectors for `jStar`, the
recovered value is identically `DB iStar jStar`. -/
theorem onionPIRv2_endToEnd_correct {A : Type*} [CommRing A] {B D₀ h : ℕ}
    (s : A) (C : Fin B → Fin D₀ → A × A) (DB : Matrix (Fin D₀) (Fin (2 ^ h)) A)
    (b : Fin B) (iStar : Fin D₀) (jStar : Fin (2 ^ h))
    (hRow : ∀ k : Fin D₀, bfvPhase s (C b k) = if k = iStar then 1 else 0) :
    colTor h (bitSelectors A h jStar) (fun j ↦ bfvPhase s (rowSelPoly C DB b j)) =
      DB iStar jStar := by
  have hrowSel : (fun j : Fin (2 ^ h) ↦ bfvPhase s (rowSelPoly C DB b j)) =
      fun j ↦ DB iStar j := by
    funext j
    exact rowSelPoly_oneHot_exact s C DB b iStar hRow j
  rw [hrowSel]
  exact colTor_bitSelect h jStar (fun j ↦ DB iStar j)

end ColTor

/-! ### Multi-GPU `D₁`-Sharding and Response Aggregation Equivalence -/

section MultiGPUSharding

/-- Contiguous `D₁`-axis database shard assigned to GPU `u : Fin (2 ^ g)` when `D₁ = 2 ^ (g + r)`
(`main.tex:739-741`): GPU `u` stores `D₀ × 2 ^ r` records indexed by
`u * 2 ^ r + j'`. -/
def dbShard {A : Type*} {D₀ g r : ℕ}
    (DB : Matrix (Fin D₀) (Fin (2 ^ (g + r))) A) (u : Fin (2 ^ g)) :
    Matrix (Fin D₀) (Fin (2 ^ r)) A :=
  Matrix.of fun k j' ↦
    DB k ⟨u.val * 2 ^ r + j'.val, by
      have hu := u.isLt
      have hj := j'.isLt
      have hmul : (u.val + 1) * 2 ^ r ≤ 2 ^ g * 2 ^ r := Nat.mul_le_mul_right _ hu
      rw [← pow_add] at hmul
      nlinarith⟩

/-- Sharded multi-GPU ColTor (`main.tex:740-743`): each of the `2 ^ g` GPUs runs `r` local
tournament stages on its `2 ^ r`-column shard using the lower `r` selectors, emits a single
partial result, and the final `g` stages aggregate the `2 ^ g` partial results using the upper
`g` selectors. -/
def shardedColTor {R : Type*} [CommRing R] (g r : ℕ)
    (s : Fin (g + r) → R) (v : Fin (2 ^ (g + r)) → R) : R :=
  colTor g (fun t ↦ s ⟨r + t.val, by omega⟩) fun u : Fin (2 ^ g) ↦
    colTor r (fun t ↦ s ⟨t.val, by omega⟩) fun j' : Fin (2 ^ r) ↦
      v ⟨u.val * 2 ^ r + j'.val, by
        have hu := u.isLt
        have hj := j'.isLt
        have hmul : (u.val + 1) * 2 ^ r ≤ 2 ^ g * 2 ^ r := Nat.mul_le_mul_right _ hu
        rw [← pow_add] at hmul
        nlinarith⟩

/-- **Multi-GPU ColTor Sharding Associativity (`main.tex:739-748`)**: for EVERY commutative
ring `R` and arbitrary selector vector `s : Fin (g + r) → R`, sharding `D₁ = 2 ^ (g + r)`
across `2 ^ g` GPUs (each performing `r` local stages and transmitting 1 partial result for
`g`-stage aggregation) produces the exact same result as monolithic single-GPU ColTor. -/
theorem shardedColTor_eq_colTor {R : Type*} [CommRing R] (g : ℕ) :
    ∀ (r : ℕ) (s : Fin (g + r) → R) (v : Fin (2 ^ (g + r)) → R),
      shardedColTor g r s v = colTor (g + r) s v
  | 0, s, v => by
    simp only [shardedColTor, colTor, pow_zero, mul_one, add_zero, zero_add]
    rfl
  | r + 1, s, v => by
    have hstep : shardedColTor g (r + 1) s v =
        shardedColTor g r (fun t ↦ s t.succ)
          (fun i : Fin (2 ^ (g + r)) ↦
            cmux (s 0)
              (v ⟨2 * i.val, by
                have := i.isLt
                have hpow : 2 ^ (g + (r + 1)) = 2 * 2 ^ (g + r) := by
                  rw [← Nat.add_assoc, pow_succ']
                omega⟩)
              (v ⟨2 * i.val + 1, by
                have := i.isLt
                have hpow : 2 ^ (g + (r + 1)) = 2 * 2 ^ (g + r) := by
                  rw [← Nat.add_assoc, pow_succ']
                omega⟩)) := by
      simp only [shardedColTor, colTor]
      congr 1
      · funext t
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      · funext u
        congr 1
        funext j'
        congr 1
        · congr 1
          apply Fin.ext
          simp only [pow_succ']
          ring
        · congr 1
          apply Fin.ext
          simp only [pow_succ']
          ring
    rw [hstep, shardedColTor_eq_colTor g r]
    rfl

/-- **End-to-End Multi-GPU Sharded RowSel + ColTor Equivalence (`main.tex:739-748`)**:
executing RowSel and local `r`-stage ColTor independently on each GPU's `D₀ × 2^r` database
shard and aggregating the `2^g` partial ciphertexts matches single-GPU execution identically. -/
theorem multiGPU_shardedPIR_eq_singleGPU {A : Type*} [CommRing A] {B D₀ g r : ℕ}
    (sKey : A) (C : Fin B → Fin D₀ → A × A) (DB : Matrix (Fin D₀) (Fin (2 ^ (g + r))) A)
    (b : Fin B) (sel : Fin (g + r) → A) :
    colTor g (fun t ↦ sel ⟨r + t.val, by omega⟩) (fun u : Fin (2 ^ g) ↦
      colTor r (fun t ↦ sel ⟨t.val, by omega⟩) fun j' : Fin (2 ^ r) ↦
        bfvPhase sKey (rowSelPoly C (dbShard DB u) b j')) =
    colTor (g + r) sel (fun j ↦ bfvPhase sKey (rowSelPoly C DB b j)) := by
  have hshard :
      (fun u : Fin (2 ^ g) ↦
        colTor r (fun t ↦ sel ⟨t.val, by omega⟩) fun j' : Fin (2 ^ r) ↦
          bfvPhase sKey (rowSelPoly C (dbShard DB u) b j')) =
      (fun u : Fin (2 ^ g) ↦
        colTor r (fun t ↦ sel ⟨t.val, by omega⟩) fun j' : Fin (2 ^ r) ↦
          bfvPhase sKey (rowSelPoly C DB b ⟨u.val * 2 ^ r + j'.val, by
            have hu := u.isLt
            have hj := j'.isLt
            have hmul : (u.val + 1) * 2 ^ r ≤ 2 ^ g * 2 ^ r := Nat.mul_le_mul_right _ hu
            rw [← pow_add] at hmul
            nlinarith⟩)) := by
    funext u
    congr 1
    funext j'
    congr 1
    exact rowSelPoly_congr_col C (dbShard DB u) DB b j' _ fun k ↦ rfl
  rw [hshard]
  exact shardedColTor_eq_colTor g r sel (fun j ↦ bfvPhase sKey (rowSelPoly C DB b j))

end MultiGPUSharding

/-! ### Batch-Parallel ExpandQuery + All-Gather and Volume/Capacity Identities -/

section MultiGPUAllGather

/-- Batch-parallel ExpandQuery with All-Gather (`main.tex:749-758`): partitions a batch of
`nGPU * bLoc` client queries evenly across `nGPU` GPUs (each expanding `bLoc` queries) and
reassembles the full expanded ciphertext table across all GPUs. -/
def allGatherExpandQuery {Query Out : Type*} {nGPU bLoc D₀ : ℕ}
    (expandFn : Query → Fin D₀ → Out) (queries : Fin (nGPU * bLoc) → Query)
    (b : Fin (nGPU * bLoc)) (k : Fin D₀) : Out :=
  let ui := finProdFinEquiv.symm b
  let localExpanded : Fin nGPU → Fin bLoc → Fin D₀ → Out :=
    fun u i ↦ expandFn (queries (finProdFinEquiv (u, i)))
  localExpanded ui.1 ui.2 k

/-- **All-Gather ExpandQuery Semantic Equivalence (`main.tex:749-753`)**: distributing
ExpandQuery across `nGPU` GPUs and all-gathering produces the exact same expanded ciphertext
table as redundantly running ExpandQuery on all `nGPU * bLoc` queries on every GPU. -/
theorem allGatherExpandQuery_eq_redundant {Query Out : Type*} {nGPU bLoc D₀ : ℕ}
    (expandFn : Query → Fin D₀ → Out) (queries : Fin (nGPU * bLoc) → Query) :
    allGatherExpandQuery expandFn queries = fun b k ↦ expandFn (queries b) k := by
  funext b k
  simp only [allGatherExpandQuery, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Total inter-GPU data volume (in bytes or KiB) transferred by ExpandQuery all-gather
(`main.tex:754-756,860`): `batch * D₀ * ctBytes`, independent of `D₁` and `nGPU`. -/
def allGatherVolume (batch D₀ ctBytes : ℕ) : ℕ :=
  batch * D₀ * ctBytes

/-- Exact sharded capacity, all-gather volume, ColTor stage-0 working-set, and ExpandQuery
ciphertext count identities (`main.tex:349,467-469,740,754-756,860`):
1. Sharded capacity scales linearly by `nGPU`: `nGPU * (D₀ * Dloc) = D₀ * (nGPU * Dloc)`.
2. All-gather volume for `batch = 32, D₀ = 256, ctBytes = 128 KiB` is `1 GiB` (`1,048,576 KiB`).
3. ColTor stage-0 transient working set for `256` active ciphertexts, `ℓ = 5`, `128 KiB`,
   `batch = 32` is `5 GiB` (`5,242,880 KiB`).
4. ExpandQuery ciphertext budget `D₀ + log₂(D₁) * ℓ` for `D₀ = 256, log₂(D₁) = 8, ℓ = 5` is
   `296 < 2¹² = 4096`. -/
theorem multiGPU_volume_and_capacity_identities (nGPU D₀ Dloc : ℕ) :
    nGPU * (D₀ * Dloc) = D₀ * (nGPU * Dloc) ∧
    allGatherVolume 32 256 128 = 1024 * 1024 ∧
    256 * 5 * 128 * 32 = 5 * 1024 * 1024 ∧
    256 + 8 * 5 < 2 ^ 12 := by
  refine ⟨by ring, by decide, by decide, by decide⟩

end MultiGPUAllGather

/-! ### Stage-Aware Hybrid Kernel Execution Scheduling -/

section HybridScheduling

/-- Execution kernel granularity for ExpandQuery and ColTor stages (`main.tex:490-516,595-612`):
`operationLevel` (separate fine-grained kernels maximizing SM occupancy when L2-resident) vs.
`stageLevel` (fused single-stage kernel eliminating DRAM spills when exceeding L2 capacity). -/
inductive KernelGranularity where
  | operationLevel
  | stageLevel
  deriving DecidableEq, Repr

/-- Stage working-set footprint in ExpandQuery at tree depth `depth` (`main.tex:463-464`):
`2 ^ depth * batch * ell * polyBytes` (doubles at every depth of the expansion tree). -/
def expandQueryWorkingSet (batch ell polyBytes depth : ℕ) : ℕ :=
  2 ^ depth * batch * ell * polyBytes

/-- Stage working-set footprint in ColTor at stage `stage < height` (`main.tex:466-469`):
`2 ^ (height - 1 - stage) * batch * ell * ctBytes` (halves at every tournament stage). -/
def colTorWorkingSet (batch ell ctBytes height stage : ℕ) : ℕ :=
  2 ^ (height - 1 - stage) * batch * ell * ctBytes

/-- Static L2-capacity hybrid kernel selector (`main.tex:599,610-611`): selects
`operationLevel` when the stage working set fits in L2 cache (`ws ≤ capL2`), and switches to
`stageLevel` once L2 capacity is exceeded (`capL2 < ws`). -/
def selectKernel (ws capL2 : ℕ) : KernelGranularity :=
  if ws ≤ capL2 then .operationLevel else .stageLevel

/-- ExpandQuery working set is monotone increasing in tree depth. -/
theorem expandQueryWorkingSet_mono (batch ell polyBytes : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    expandQueryWorkingSet batch ell polyBytes d₁ ≤
      expandQueryWorkingSet batch ell polyBytes d₂ := by
  simp only [expandQueryWorkingSet]
  have hpow : 2 ^ d₁ ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by omega) h
  exact Nat.mul_le_mul_right polyBytes (Nat.mul_le_mul_right ell (Nat.mul_le_mul_right batch hpow))

/-- ColTor working set is antitone (decreasing) in tournament stage index. -/
theorem colTorWorkingSet_antitone (batch ell ctBytes height : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    colTorWorkingSet batch ell ctBytes height s₂ ≤
      colTorWorkingSet batch ell ctBytes height s₁ := by
  simp only [colTorWorkingSet]
  have hpow : 2 ^ (height - 1 - s₂) ≤ 2 ^ (height - 1 - s₁) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul_right ctBytes (Nat.mul_le_mul_right ell (Nat.mul_le_mul_right batch hpow))

/-- **ColTor Prefix/Suffix Partition (`main.tex:549-566,599-611`)**: once a ColTor stage fits
in L2 cache (`operationLevel`), every subsequent deeper stage `s₂ ≥ s₁` also stays
`operationLevel`. -/
theorem colTor_selectKernel_suffix (batch ell ctBytes height capL2 : ℕ) {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂)
    (hop : selectKernel (colTorWorkingSet batch ell ctBytes height s₁) capL2 = .operationLevel) :
    selectKernel (colTorWorkingSet batch ell ctBytes height s₂) capL2 = .operationLevel := by
  simp only [selectKernel] at hop ⊢
  split_ifs at hop with hle
  have hle2 : colTorWorkingSet batch ell ctBytes height s₂ ≤ capL2 :=
    (colTorWorkingSet_antitone batch ell ctBytes height h).trans hle
  simp only [hle2, ↓reduceIte]

/-- **Unique Static Transition Boundary for ExpandQuery (`main.tex:610-611`)**:
for positive `batch`, `ell`, `polyBytes` and any L2 cache capacity `capL2`, there exists a
unique depth `dStar` statically determined from `(batch, ell, polyBytes, capL2)` such that
stages `d < dStar` use `operationLevel` kernels and stages `d ≥ dStar` use `stageLevel`
kernels. -/
theorem expandQuery_single_transition_boundary {batch ell polyBytes : ℕ}
    (hB : 0 < batch) (hL : 0 < ell) (hP : 0 < polyBytes) (capL2 : ℕ) :
    ∃! dStar : ℕ, ∀ d : ℕ,
      selectKernel (expandQueryWorkingSet batch ell polyBytes d) capL2 =
        if d < dStar then .operationLevel else .stageLevel := by
  have hex : ∃ d : ℕ, capL2 < expandQueryWorkingSet batch ell polyBytes d := by
    refine ⟨capL2 + 1, ?_⟩
    have hpow : capL2 + 1 ≤ 2 ^ (capL2 + 1) := by
      exact le_of_lt (Nat.lt_two_pow_self)
    have hprod : 1 ≤ batch * ell * polyBytes := by
      have h1 : 1 ≤ batch * ell := Nat.mul_pos hB hL
      exact Nat.mul_pos h1 hP
    have hws : expandQueryWorkingSet batch ell polyBytes (capL2 + 1) =
        2 ^ (capL2 + 1) * (batch * ell * polyBytes) := by
      simp only [expandQueryWorkingSet]
      ring
    rw [hws]
    nlinarith
  classical
  let dStar := Nat.find hex
  refine ⟨dStar, ?_, ?_⟩
  · intro d
    simp only [selectKernel]
    by_cases hlt : d < dStar
    · have hle : expandQueryWorkingSet batch ell polyBytes d ≤ capL2 :=
        Nat.le_of_not_lt (Nat.find_min hex hlt)
      simp only [hle, hlt, ↓reduceIte]
    · have hge : dStar ≤ d := Nat.le_of_not_lt hlt
      have hgt : capL2 < expandQueryWorkingSet batch ell polyBytes d :=
        lt_of_lt_of_le (Nat.find_spec hex)
          (expandQueryWorkingSet_mono batch ell polyBytes hge)
      have hnot : ¬ expandQueryWorkingSet batch ell polyBytes d ≤ capL2 := Nat.not_le_of_gt hgt
      simp only [hnot, hlt, ↓reduceIte]
  · intro d' hd'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hd' d'
      have hle : expandQueryWorkingSet batch ell polyBytes d' ≤ capL2 :=
        Nat.le_of_not_lt (Nat.find_min hex hlt)
      simp only [selectKernel, hle, ↓reduceIte, lt_irrefl] at h1
      cases h1
    · have h1 := hd' dStar
      have hgt_ws : capL2 < expandQueryWorkingSet batch ell polyBytes dStar := Nat.find_spec hex
      have hnot : ¬ expandQueryWorkingSet batch ell polyBytes dStar ≤ capL2 :=
        Nat.not_le_of_gt hgt_ws
      simp only [selectKernel, hnot, hgt, ↓reduceIte] at h1
      cases h1

/-- **Monotonicity of Transition Boundary in L2 Cache Capacity (`main.tex:832`)**:
GPUs with smaller L2 cache capacity (`cap₁ ≤ cap₂`, e.g., A100 40 MB vs. RTX 4090 72 MB vs.
RTX 5090 96 MB) switch to `stageLevel` kernels weakly earlier (`dStar₁ ≤ dStar₂`). -/
theorem expandQuery_boundary_mono_capL2 {batch ell polyBytes cap₁ cap₂ dStar₁ dStar₂ : ℕ}
    (hcap : cap₁ ≤ cap₂)
    (h₁ : ∀ d, selectKernel (expandQueryWorkingSet batch ell polyBytes d) cap₁ =
      if d < dStar₁ then .operationLevel else .stageLevel)
    (h₂ : ∀ d, selectKernel (expandQueryWorkingSet batch ell polyBytes d) cap₂ =
      if d < dStar₂ then .operationLevel else .stageLevel) :
    dStar₁ ≤ dStar₂ := by
  by_contra hlt
  have hgt : dStar₂ < dStar₁ := Nat.lt_of_not_ge hlt
  have heq1 := h₁ dStar₂
  have heq2 := h₂ dStar₂
  simp only [selectKernel, hgt, ↓reduceIte, lt_irrefl] at heq1 heq2
  split_ifs at heq1 with hle1
  have hle2 : expandQueryWorkingSet batch ell polyBytes dStar₂ ≤ cap₂ := hle1.trans hcap
  simp only [hle2, ↓reduceIte] at heq2
  cases heq2

/-- **Antitonicity of Transition Boundary in Batch Size (`main.tex:552`)**:
increasing the batch size (`B₁ ≤ B₂`) shifts the ExpandQuery transition boundary to
`stageLevel` kernels weakly earlier (`dStar₂ ≤ dStar₁`). -/
theorem expandQuery_boundary_antitone_batch {B₁ B₂ ell polyBytes capL2 dStar₁ dStar₂ : ℕ}
    (hB : B₁ ≤ B₂)
    (h₁ : ∀ d, selectKernel (expandQueryWorkingSet B₁ ell polyBytes d) capL2 =
      if d < dStar₁ then .operationLevel else .stageLevel)
    (h₂ : ∀ d, selectKernel (expandQueryWorkingSet B₂ ell polyBytes d) capL2 =
      if d < dStar₂ then .operationLevel else .stageLevel) :
    dStar₂ ≤ dStar₁ := by
  by_contra hlt
  have hgt : dStar₁ < dStar₂ := Nat.lt_of_not_ge hlt
  have heq1 := h₁ dStar₁
  have heq2 := h₂ dStar₁
  simp only [selectKernel, hgt, ↓reduceIte, lt_irrefl] at heq1 heq2
  split_ifs at heq2 with hle2
  have hws : expandQueryWorkingSet B₁ ell polyBytes dStar₁ ≤
      expandQueryWorkingSet B₂ ell polyBytes dStar₁ := by
    simp only [expandQueryWorkingSet]
    exact Nat.mul_le_mul_right polyBytes (Nat.mul_le_mul_right ell (Nat.mul_le_mul_left _ hB))
  have hle1 : expandQueryWorkingSet B₁ ell polyBytes dStar₁ ≤ capL2 := hws.trans hle2
  simp only [hle1, ↓reduceIte] at heq1
  cases heq1

/-- Concrete non-degenerate GPU L2-capacity witness (`main.tex:463-464,828,832`):
at `batch = 32`, `ℓ = 5`, `polyBytes = 64 KiB` (`10 MiB` base working set), the unique
ExpandQuery transition depth is `dStar = 3` on A100 (`40 MiB`) and RTX 4090 (`72 MiB`), and
`dStar = 4` on RTX 5090 (`96 MiB`). -/
theorem hybrid_transition_gpu_witness :
    (∀ d, selectKernel (expandQueryWorkingSet 32 5 64 d) (40 * 1024) =
      if d < 3 then .operationLevel else .stageLevel) ∧
    (∀ d, selectKernel (expandQueryWorkingSet 32 5 64 d) (72 * 1024) =
      if d < 3 then .operationLevel else .stageLevel) ∧
    (∀ d, selectKernel (expandQueryWorkingSet 32 5 64 d) (96 * 1024) =
      if d < 4 then .operationLevel else .stageLevel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    simp only [selectKernel, expandQueryWorkingSet]
    by_cases hlt : d < 3
    · have hpow : 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : 2 ^ d * 32 * 5 * 64 ≤ 40 * 1024 := by omega
      simp only [hle, hlt, ↓reduceIte]
    · have hpow : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hnot : ¬ 2 ^ d * 32 * 5 * 64 ≤ 40 * 1024 := by omega
      simp only [hnot, hlt, ↓reduceIte]
  · intro d
    simp only [selectKernel, expandQueryWorkingSet]
    by_cases hlt : d < 3
    · have hpow : 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : 2 ^ d * 32 * 5 * 64 ≤ 72 * 1024 := by omega
      simp only [hle, hlt, ↓reduceIte]
    · have hpow : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hnot : ¬ 2 ^ d * 32 * 5 * 64 ≤ 72 * 1024 := by omega
      simp only [hnot, hlt, ↓reduceIte]
  · intro d
    simp only [selectKernel, expandQueryWorkingSet]
    by_cases hlt : d < 4
    · have hpow : 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : 2 ^ d * 32 * 5 * 64 ≤ 96 * 1024 := by omega
      simp only [hle, hlt, ↓reduceIte]
    · have hpow : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hnot : ¬ 2 ^ d * 32 * 5 * 64 ≤ 96 * 1024 := by omega
      simp only [hnot, hlt, ↓reduceIte]

end HybridScheduling

end Papers.arxiv_2604_04696
