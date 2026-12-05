module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v1),
   https://arxiv.org/abs/2608.20671v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2608_20671.Codec

/-!
# Transpiler Layout and Reconstruction Interface Guarantee

This module formalizes Section 2.2, Algorithm 1, Figure 2, and Appendix C of Takuma Imamura,
*Bootstrapping Mutual Attestation with Kleene's Second
Recursion Theorem* (`arXiv:2608.20671v1`):

1. **Template representation and syntactic node-id rewriting**: `BodySegment` and `NodeTemplate`
   model a finite family of node templates with byte-string identifiers and bodies containing
   designated node-id references, together with `rawBody` and `rewriteBody` replacing each
   reference to node-id $M$ with a call to `render(M)`.
2. **Emitted node layout**: `emittedLayout`,
   `transpileData`, and `emittedNode` construct the exact emitted layout
   $e_N = H \parallel \mathrm{SELF}(N) \parallel \mathrm{DATA}(d) \parallel F \parallel
   \widehat{P}_N$ and prove shared-component invariance `emittedNode_shared_components`.
3. **Reconstruction interface guarantee**:
   `renderFromData` and `renderSource` formalize Algorithm 1 and prove unconditional byte-for-byte
   peer reconstruction `renderSource_emittedNode` (`render(e_N, M) = e_M` for all $N, M \in
   \mathcal{N}$), instantiated concretely on `twoNodeTemplate` (`__NODE1`, `__NODE2`).

## Main declarations

- `Papers.arxiv_2608_20671.BodySegment`, `Papers.arxiv_2608_20671.NodeTemplate`,
  `Papers.arxiv_2608_20671.rawBody`, `Papers.arxiv_2608_20671.rewriteBody`,
  `Papers.arxiv_2608_20671.rewriteBody_length_bounds`
- `Papers.arxiv_2608_20671.escapeLineBytes`, `Papers.arxiv_2608_20671.selfAssign`,
  `Papers.arxiv_2608_20671.dataAssign`, `Papers.arxiv_2608_20671.emittedLayout`,
  `Papers.arxiv_2608_20671.templateRecord`, `Papers.arxiv_2608_20671.transpileData`,
  `Papers.arxiv_2608_20671.emittedNode`,
  `Papers.arxiv_2608_20671.emittedNode_shared_components`
- `Papers.arxiv_2608_20671.renderFromData`, `Papers.arxiv_2608_20671.extractDataPayload`,
  `Papers.arxiv_2608_20671.renderSource`, `Papers.arxiv_2608_20671.renderSource_emittedNode`
- `Papers.arxiv_2608_20671.twoNodeTemplate`,
  `Papers.arxiv_2608_20671.twoNodeTemplate_mutual_reconstruction`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v1`):
  - `\label{sec:transpiler}` (lines 276–307) & `\label{app:design}` (lines 1139–1255):
    `BodySegment`, `NodeTemplate`, `rawBody`, `rewriteBody`, `emittedNode`,
    `emittedNode_shared_components`, `renderFromData`, `renderSource`,
    `renderSource_emittedNode`, `twoNodeTemplate`, `twoNodeTemplate_mutual_reconstruction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20671

/-! ### Fixed Layout Delimiters, Template Bodies, and Rewriting -/

/-- Fixed shared header `H` (`"# transpiled\n"`, ASCII bytes) placed at the start of every emitted
node. -/
def sharedHeader : Bytes :=
  [35, 32, 116, 114, 97, 110, 115, 112, 105, 108, 101, 100, 10]

/-- Fixed reconstruction framework `F` (`"def render(m): pass\n"`, ASCII bytes) defining `decode`
and `render`. -/
def sharedFramework : Bytes :=
  [100, 101, 102, 32, 114, 101, 110, 100, 101, 114, 40, 109, 41, 58, 32, 112, 97, 115, 115, 10]

/-- Prefix `"render('"` of a rewritten `render(...)` call replacing a node-id reference. -/
def renderCallPrefix : Bytes :=
  [114, 101, 110, 100, 101, 114, 40, 39]

/-- Suffix `"')"` of a rewritten `render(...)` call replacing a node-id reference. -/
def renderCallSuffix : Bytes :=
  [39, 41]

/-- Prefix `"SELF = '"` of the per-node `SELF` assignment. -/
def selfAssignPrefix : Bytes :=
  [83, 69, 76, 70, 32, 61, 32, 39]

/-- Suffix `"'\n"` of the per-node `SELF` assignment. -/
def selfAssignSuffix : Bytes :=
  [39, 10]

/-- Prefix `"DATA = '"` of the shared `DATA` assignment. -/
def dataAssignPrefix : Bytes :=
  [68, 65, 84, 65, 32, 61, 32, 39]

/-- Suffix `"'\n"` of the shared `DATA` assignment. -/
def dataAssignSuffix : Bytes :=
  [39, 10]

/-- A segment of a node template body: either literal source bytes or a designated reference to a
node identifier `target : ι`. -/
inductive BodySegment (ι : Type*) : Type _
  | raw (bytes : Bytes) : BodySegment ι
  | ref (target : ι) : BodySegment ι
  deriving DecidableEq

/-- Un-rewritten source bytes `P_N` of a segmented body, expanding each `.ref M` to `nodeId M`. -/
def rawBody {ι : Type*} (nodeId : ι → Bytes) : List (BodySegment ι) → Bytes
  | [] => []
  | .raw b :: rest => b ++ rawBody nodeId rest
  | .ref target :: rest => nodeId target ++ rawBody nodeId rest

/-- Rewritten body `P̂_N`, replacing each `.ref M` with `render('<nodeId M>')`. -/
def rewriteBody {ι : Type*} (nodeId : ι → Bytes) : List (BodySegment ι) → Bytes
  | [] => []
  | .raw b :: rest => b ++ rewriteBody nodeId rest
  | .ref target :: rest =>
      renderCallPrefix ++ nodeId target ++ renderCallSuffix ++ rewriteBody nodeId rest

/-- Byte-length comparison between `rawBody` and `rewriteBody`: rewriting neither shrinks the
body nor expands it by more than `1 + |renderCallPrefix| + |renderCallSuffix|` per byte when
every node identifier is nonempty. -/
theorem rewriteBody_length_bounds {ι : Type*} {nodeId : ι → Bytes}
    (hne : ∀ i : ι, 1 ≤ (nodeId i).length) (segs : List (BodySegment ι)) :
    (rawBody nodeId segs).length ≤ (rewriteBody nodeId segs).length ∧
      (rewriteBody nodeId segs).length ≤
        (1 + renderCallPrefix.length + renderCallSuffix.length) *
          (rawBody nodeId segs).length := by
  induction segs with
  | nil => simp [rawBody, rewriteBody]
  | cons seg rest ih =>
    cases seg with
    | raw b =>
      simp only [rawBody, rewriteBody, List.length_append]
      have hmul : (1 + renderCallPrefix.length + renderCallSuffix.length) *
          (b.length + (rawBody nodeId rest).length) =
          (1 + renderCallPrefix.length + renderCallSuffix.length) * b.length +
            (1 + renderCallPrefix.length + renderCallSuffix.length) *
              (rawBody nodeId rest).length := Nat.mul_add _ _ _
      refine ⟨Nat.add_le_add_left ih.1 _, ?_⟩
      rw [hmul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) ih.2
    | ref target =>
      simp only [rawBody, rewriteBody, List.length_append]
      have h1 : 1 ≤ (nodeId target).length := hne target
      have hmul : (1 + renderCallPrefix.length + renderCallSuffix.length) *
          ((nodeId target).length + (rawBody nodeId rest).length) =
          (1 + renderCallPrefix.length + renderCallSuffix.length) * (nodeId target).length +
            (1 + renderCallPrefix.length + renderCallSuffix.length) *
              (rawBody nodeId rest).length := Nat.mul_add _ _ _
      have hterm : renderCallPrefix.length + (nodeId target).length + renderCallSuffix.length ≤
          (1 + renderCallPrefix.length + renderCallSuffix.length) * (nodeId target).length := by
        have ha : renderCallPrefix.length * 1 ≤ renderCallPrefix.length * (nodeId target).length :=
          Nat.mul_le_mul_left _ h1
        have hb : renderCallSuffix.length * 1 ≤ renderCallSuffix.length * (nodeId target).length :=
          Nat.mul_le_mul_left _ h1
        have hdist : (1 + renderCallPrefix.length + renderCallSuffix.length) *
            (nodeId target).length =
            1 * (nodeId target).length + renderCallPrefix.length * (nodeId target).length +
              renderCallSuffix.length * (nodeId target).length := by
          simp only [Nat.add_mul]
        omega
      refine ⟨by omega, ?_⟩
      rw [hmul]
      exact Nat.add_le_add hterm ih.2

/-- A multi-node transpiler input template over a finite node index type `ι`: distinct byte
identifiers `nodeId i` and
segmented bodies `body i` for each node `i : ι`. -/
structure NodeTemplate (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Distinct node identifier bytes for each node. -/
  nodeId : ι → Bytes
  /-- Injectivity of node identifiers. -/
  nodeId_injective : Function.Injective nodeId
  /-- Every node identifier is nonempty (`≥ 1` byte). -/
  nodeId_nonempty : ∀ i : ι, 1 ≤ (nodeId i).length
  /-- Segmented pseudocode body for each node. -/
  body : ι → List (BodySegment ι)

/-! ### Emitted Node Layout and Algorithm 1 `render` Interface Guarantee -/

/-- Escape newline (`10`) and backslash (`92`) bytes so single-line string assignments never embed
raw line breaks. -/
def escapeLineBytes : Bytes → Bytes
  | [] => []
  | b :: rest =>
      if b == 10 then
        92 :: 110 :: escapeLineBytes rest
      else if b == 92 then
        92 :: 92 :: escapeLineBytes rest
      else
        b :: escapeLineBytes rest

private lemma escapeLineBytes_ne_newline (id : Bytes) :
    ∀ c ∈ escapeLineBytes id, c ≠ 10 := by
  have h92 : (92 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 92 = 10 at this; omega
  have h110 : (110 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 110 = 10 at this; omega
  induction id with
  | nil => intro _ hc; cases hc
  | cons b rest ih =>
    intro c hc
    dsimp only [escapeLineBytes] at hc
    split_ifs at hc with hb10 hb92
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · exact h92
      · exact h110
      · exact ih c hr
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · exact h92
      · exact h92
      · exact ih c hr
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hr
      · intro rfl; exact hb10 (beq_self_eq_true _)
      · exact ih c hr

private lemma escapeLineBytes_length_bounds (id : Bytes) :
    id.length ≤ (escapeLineBytes id).length ∧ (escapeLineBytes id).length ≤ 2 * id.length := by
  induction id with
  | nil => simp [escapeLineBytes]
  | cons b rest ih =>
    dsimp only [escapeLineBytes, List.length_cons]
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- One-line `SELF` assignment block $\mathrm{SELF}(N)$ (`\label{app:design}`, line 1184). -/
def selfAssign (id : Bytes) : Bytes :=
  selfAssignPrefix ++ escapeLineBytes id ++ selfAssignSuffix

/-- One-line `DATA` assignment block $\mathrm{DATA}(d)$ (`\label{app:design}`, line 1184). -/
def dataAssign (d : Bytes) : Bytes :=
  dataAssignPrefix ++ d ++ dataAssignSuffix

/-- Emitted source code $e_N := H \parallel \mathrm{SELF}(N) \parallel \mathrm{DATA}(d)
\parallel F \parallel \widehat{P}_N$ (`\label{app:design}`, line 1182). -/
def emittedLayout (H F id d bodyHat : Bytes) : Bytes :=
  H ++ selfAssign id ++ dataAssign d ++ F ++ bodyHat

/-- Construct the canonical record $\mathcal{D}$ of a `NodeTemplate` over `Fin k`. -/
def templateRecord {k : ℕ} (τ : NodeTemplate (Fin k)) : CanonicalRecord where
  header := sharedHeader
  framework := sharedFramework
  entries := (List.finRange k).map fun i ↦ (τ.nodeId i, rewriteBody τ.nodeId (τ.body i))

/-- Encoded shared data blob $d$ produced by transpiling `τ`. -/
def transpileData {k : ℕ} (τ : NodeTemplate (Fin k)) : Bytes :=
  encodeRecord (templateRecord τ)

/-- Complete emitted source file $e_i$ for node `i : Fin k` (`\label{app:design}`, line 1182). -/
def emittedNode {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) : Bytes :=
  emittedLayout sharedHeader sharedFramework (τ.nodeId i) (transpileData τ)
    (rewriteBody τ.nodeId (τ.body i))

/-- Shared-component invariance: every emitted node shares the exact same
header $H$, embedded data block $\mathrm{DATA}(d)$, and reconstruction framework $F$. -/
theorem emittedNode_shared_components {k : ℕ} (τ : NodeTemplate (Fin k)) (i j : Fin k) :
    ∃ (selfI bodyHatI selfJ bodyHatJ : Bytes),
      emittedNode τ i = sharedHeader ++ selfI ++ dataAssign (transpileData τ) ++
        sharedFramework ++ bodyHatI ∧
      emittedNode τ j = sharedHeader ++ selfJ ++ dataAssign (transpileData τ) ++
        sharedFramework ++ bodyHatJ := by
  exact ⟨selfAssign (τ.nodeId i), rewriteBody τ.nodeId (τ.body i),
    selfAssign (τ.nodeId j), rewriteBody τ.nodeId (τ.body j), rfl, rfl⟩

/-- Linear byte-length bounds for `transpileData τ` in terms of the rewritten entry lengths. -/
theorem transpileData_length_entry_bounds {k : ℕ} (τ : NodeTemplate (Fin k)) :
    let entrySum := (((List.finRange k).map fun i ↦
      (τ.nodeId i, rewriteBody τ.nodeId (τ.body i))).map
        fun p ↦ p.1.length + p.2.length).sum
    entrySum ≤ (transpileData τ).length ∧
      (transpileData τ).length ≤
        4 * sharedHeader.length + 4 * sharedFramework.length + 6 * k + 4 * entrySum + 10 := by
  have hb := encodeRecord_length_bounds (templateRecord τ)
  simpa only [transpileData, templateRecord, List.length_map, List.length_finRange] using hb

/-- Linear byte-length bounds for `emittedNode τ i` in terms of `transpileData τ`, `nodeId i`,
and `rewriteBody τ.nodeId (τ.body i)`. -/
theorem emittedNode_length_entry_bounds {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) :
    (transpileData τ).length ≤ (emittedNode τ i).length ∧
      (emittedNode τ i).length ≤
        sharedHeader.length + selfAssignPrefix.length + 2 * (τ.nodeId i).length +
          selfAssignSuffix.length + dataAssignPrefix.length + (transpileData τ).length +
          dataAssignSuffix.length + sharedFramework.length +
          (rewriteBody τ.nodeId (τ.body i)).length := by
  have hesc := escapeLineBytes_length_bounds (τ.nodeId i)
  unfold emittedNode emittedLayout selfAssign dataAssign
  simp only [List.length_append]
  omega

/-- Constant byte-length summary of the fixed header, framework, and delimiter wrappers. -/
theorem fixed_wrapper_lengths :
    sharedHeader.length = 13 ∧ sharedFramework.length = 20 ∧
      renderCallPrefix.length = 8 ∧ renderCallSuffix.length = 2 ∧
      selfAssignPrefix.length = 8 ∧ selfAssignSuffix.length = 2 ∧
      dataAssignPrefix.length = 8 ∧ dataAssignSuffix.length = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Algorithm 1 (`\label{algo:pseudocode}`, lines 1204–1210): given the embedded data blob `d` and
a target node identifier `targetId`, decode $\mathcal{D}$, look up $\widehat{P}_M$, and
reconstruct $H \parallel \mathrm{SELF}(M) \parallel \mathrm{DATA}(d) \parallel F \parallel
\widehat{P}_M$. -/
def renderFromData (d targetId : Bytes) : Option Bytes := do
  let D ← decodeRecord d
  let entry ← D.entries.find? fun p ↦ p.1 == targetId
  some (emittedLayout D.header D.framework targetId d entry.2)

/-- Extract the embedded `DATA` payload `d` from an emitted source file `src` by locating the
`dataAssignPrefix` and `dataAssignSuffix` delimiters. -/
def extractDataPayload (src : Bytes) : Option Bytes :=
  let afterHeader := src.drop sharedHeader.length
  let afterSelf := (afterHeader.dropWhile (· != 10)).drop 1
  if dataAssignPrefix.isPrefixOf afterSelf then
    let payloadAndRest := afterSelf.drop dataAssignPrefix.length
    some (payloadAndRest.takeWhile (· != 39))
  else
    none

/-- Full runtime `render_src(M)` evaluation on an emitted node `src` (`\label{app:design}`,
line 1164): extracts `d` from `src` and executes `renderFromData d targetId`. -/
def renderSource (src targetId : Bytes) : Option Bytes := do
  let d ← extractDataPayload src
  renderFromData d targetId

private lemma dropWhile_append_cons_of_forall_ne (xs ys : Bytes) (sep : UInt8)
    (hxs : ∀ b ∈ xs, b ≠ sep) :
    (xs ++ (sep :: ys)).dropWhile (· != sep) = sep :: ys := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : (x != sep) = true := bne_iff_ne.mpr (hxs x (List.mem_cons_self ..))
    simp only [List.cons_append, List.dropWhile_cons, hx, ↓reduceIte]
    exact ih fun b hb ↦ hxs b (List.mem_cons_of_mem _ hb)

private lemma takeWhile_append_cons_of_forall_ne (xs ys : Bytes) (sep : UInt8)
    (hxs : ∀ b ∈ xs, b ≠ sep) :
    (xs ++ (sep :: ys)).takeWhile (· != sep) = xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : (x != sep) = true := bne_iff_ne.mpr (hxs x (List.mem_cons_self ..))
    simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    rw [ih fun b hb ↦ hxs b (List.mem_cons_of_mem _ hb)]

private lemma isPrefixOf_append_self (xs ys : Bytes) : xs.isPrefixOf (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private lemma extractDataPayload_emittedNode {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) :
    extractDataPayload (emittedNode τ i) = some (transpileData τ) := by
  have h10_pre : ∀ b ∈ selfAssignPrefix, b ≠ 10 := by
    simp only [selfAssignPrefix, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (intro h; have := congrArg UInt8.toNat h; dsimp at this; omega)
  have h39_ne10 : (39 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 39 = 10 at this; omega
  have h39_b64 : ∀ b ∈ transpileData τ, b ≠ 39 := encodeRecord_ne_quote _
  have hdrop_hdr : (emittedNode τ i).drop sharedHeader.length =
      selfAssign (τ.nodeId i) ++ dataAssign (transpileData τ) ++
        sharedFramework ++ rewriteBody τ.nodeId (τ.body i) := by
    simp only [emittedNode, emittedLayout, List.append_assoc, List.drop_left]
  have hline : (selfAssign (τ.nodeId i) ++ dataAssign (transpileData τ) ++
      sharedFramework ++ rewriteBody τ.nodeId (τ.body i)) =
      (selfAssignPrefix ++ escapeLineBytes (τ.nodeId i) ++ [(39 : UInt8)]) ++
        ((10 : UInt8) :: (dataAssign (transpileData τ) ++
          sharedFramework ++ rewriteBody τ.nodeId (τ.body i))) := by
    have hsuf : selfAssignSuffix = [(39 : UInt8)] ++ [(10 : UInt8)] := rfl
    simp only [selfAssign, hsuf, List.append_assoc, List.cons_append, List.nil_append]
  have hno10 :
      ∀ b ∈ selfAssignPrefix ++ escapeLineBytes (τ.nodeId i) ++ [(39 : UInt8)], b ≠ 10 := by
    intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | hb) | rfl
    · exact h10_pre b hb
    · exact escapeLineBytes_ne_newline (τ.nodeId i) b hb
    · exact h39_ne10
  have hdw := dropWhile_append_cons_of_forall_ne _
    (dataAssign (transpileData τ) ++ sharedFramework ++ rewriteBody τ.nodeId (τ.body i)) 10 hno10
  have hd_eq : (dataAssign (transpileData τ) ++
      sharedFramework ++ rewriteBody τ.nodeId (τ.body i)) =
      dataAssignPrefix ++ (transpileData τ ++
        ((39 : UInt8) :: ([(10 : UInt8)] ++ sharedFramework ++
          rewriteBody τ.nodeId (τ.body i)))) := by
    have hsuf : dataAssignSuffix = (39 : UInt8) :: [(10 : UInt8)] := rfl
    simp only [dataAssign, hsuf, List.append_assoc, List.cons_append, List.nil_append]
  have htw := takeWhile_append_cons_of_forall_ne (transpileData τ)
    ([(10 : UInt8)] ++ sharedFramework ++ rewriteBody τ.nodeId (τ.body i)) 39 h39_b64
  have hpref := isPrefixOf_append_self dataAssignPrefix
    (transpileData τ ++ ((39 : UInt8) :: ([(10 : UInt8)] ++ sharedFramework ++
      rewriteBody τ.nodeId (τ.body i))))
  rw [extractDataPayload, hdrop_hdr, hline, hdw]
  simp only [List.drop_succ_cons, List.drop_zero, hd_eq, hpref, ↓reduceIte, List.drop_left, htw]

/-- **Transpiler Interface Guarantee** (`\label{app:design}`, line 1164):
for every template `τ : NodeTemplate (Fin k)` and every pair of nodes `i, j : Fin k`, evaluating
`render(τ.nodeId j)` inside the emitted file `emittedNode τ i` reconstructs `emittedNode τ j`
byte for byte. -/
@[simp]
theorem renderSource_emittedNode {k : ℕ} (τ : NodeTemplate (Fin k)) (i j : Fin k) :
    renderSource (emittedNode τ i) (τ.nodeId j) = some (emittedNode τ j) := by
  have hdec : decodeRecord (transpileData τ) = some (templateRecord τ) :=
    decodeRecord_encodeRecord (templateRecord τ)
  have hfind : (templateRecord τ).entries.find? (fun p ↦ p.1 == τ.nodeId j) =
      some (τ.nodeId j, rewriteBody τ.nodeId (τ.body j)) := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨beq_self_eq_true _, ?_⟩
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange j)
    refine ⟨l₁.map fun m ↦ (τ.nodeId m, rewriteBody τ.nodeId (τ.body m)),
      l₂.map fun m ↦ (τ.nodeId m, rewriteBody τ.nodeId (τ.body m)),
      by simp [templateRecord, hl], ?_⟩
    intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨m, hm, rfl⟩
    have hne : m ≠ j := by
      intro hmj; subst hmj
      have hnd := List.nodup_finRange k
      rw [hl, List.nodup_append] at hnd
      exact hnd.2.2 m hm m (List.mem_cons_self ..) rfl
    simp [τ.nodeId_injective.ne hne]
  rw [renderSource, extractDataPayload_emittedNode τ i]
  change renderFromData (transpileData τ) (τ.nodeId j) = some (emittedNode τ j)
  rw [renderFromData, hdec]
  change (do let entry ← (templateRecord τ).entries.find? fun p ↦ p.1 == τ.nodeId j
             some (emittedLayout (templateRecord τ).header (templateRecord τ).framework
               (τ.nodeId j) (transpileData τ) entry.2)) = some (emittedNode τ j)
  rw [hfind]
  rfl

/-! ### Concrete Two-Node Template Instantiation (`__NODE1`, `__NODE2`, Appendix C) -/

/-- The concrete two-node template from Appendix C (`\label{app:design}`, lines 1148–1157) with
ASCII identifiers `"__NODE1"` and `"__NODE2"` mutually referencing one another. -/
def twoNodeTemplate : NodeTemplate (Fin 2) where
  nodeId := fun i ↦ match i with
    | 0 => [95, 95, 78, 79, 68, 69, 49]
    | 1 => [95, 95, 78, 79, 68, 69, 50]
  nodeId_injective := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · have hlen := congrArg (fun l : Bytes ↦ (l.drop 6).head?.map UInt8.toNat) h
      change some 49 = some 50 at hlen; injection hlen with h'; omega
    · have hlen := congrArg (fun l : Bytes ↦ (l.drop 6).head?.map UInt8.toNat) h
      change some 50 = some 49 at hlen; injection hlen with h'; omega
    · rfl
  nodeId_nonempty := fun i ↦ by fin_cases i <;> simp
  body := fun i ↦ match i with
    | 0 => [.raw [112, 101, 101, 114, 32, 61, 32], .ref 1, .raw [10]]
    | 1 => [.raw [112, 101, 101, 114, 32, 61, 32], .ref 0, .raw [10]]

/-- Verification that the transpiled two-node system `twoNodeTemplate` mutually reconstructs
each peer's exact source code byte for byte. -/
theorem twoNodeTemplate_mutual_reconstruction :
    renderSource (emittedNode twoNodeTemplate 0) (twoNodeTemplate.nodeId 1) =
      some (emittedNode twoNodeTemplate 1) ∧
    renderSource (emittedNode twoNodeTemplate 1) (twoNodeTemplate.nodeId 0) =
      some (emittedNode twoNodeTemplate 0) :=
  ⟨renderSource_emittedNode twoNodeTemplate 0 1,
    renderSource_emittedNode twoNodeTemplate 1 0⟩

end Papers.arxiv_2608_20671
