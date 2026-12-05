module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Sophie Tourret,
   "Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB",
   arXiv:2608.27087, https://arxiv.org/abs/2608.27087. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27087.Encodings
public import Papers.arxiv_2608_27087.SimplifiedEncoding

/-!
# Benchmark Generation Soundness and Concrete Paper Instances

Formalization of Section 4 ("Benchmark Generation", `main.tex:682–978`) of
Julie Cailler, Noé Delorme, and Sophie Tourret,
*Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB*
(`arXiv:2608.27087`), together with verified formalizations of all concrete circuit examples
(Figures 6–7, 9, 10, 11–12) and unconditional non-degenerate domain witnesses.

## Main definitions

* `SpceCell`, `SpceCut r c`: rectangular ASCII grid cells (`-`, `\`, `/`) and recursive
  horizontal/vertical cut-decomposition trees (`main.tex:714–763`).
* `SpceCut.toPerm`, `SpceCut.toGrid`, `spceColStep`, `spceGridTrace`: term extraction, grid
  rendering, and column-by-column wire tracing on SPCE ASCII grids.
* `Fig12Gen`, `fig12Compact`, `fig12Extended`: concrete CE instance from Figures 11–12
  (`main.tex:911–963`).

## Main results

* `SpceCut.toPerm_eq_gridTrace` and `spceCut_translation_invariant`: every cut tree of an
  $r \times c$ SPCE ASCII grid computes the exact grid wire trace, so any two feasible cut
  decompositions of the same grid produce `PermEquiv` (and `Enc2Equiv`) circuits
  (`main.tex:762, 976`).
* `spce_subgrid_rewrites_sound`: soundness of the four local SPCE grid transformations
  `(idid)`, `(idswap)`, `(inv)`, `(yaba)` (`main.tex:760`).
* `fig7_spce_equiv`, `fig9_pce_patterns_equiv`, `fig10_pce_equiv`, `pce_id_decomp_equiv`,
  `fig12_ce_equiv`: formal proofs of the concrete SPCE, PCE, and CE benchmark examples in
  Section 4 (`main.tex:733–963`).
* `clifford_nondegenerate_witness`: unconditional non-degenerate domain witnesses for the
  Clifford signature, symmetric monoidal category `CircObj`, and guarded first-order encodings.
-/

public section

namespace Papers.arxiv_2608_27087

universe u

/-! ### Section 4.1: SPCE Rectangular ASCII Grids and Cut-Tree Translation Invariance -/

/-- The three ASCII cell characters used in SPCE rectangular grids (Figure 7,
`main.tex:717–730`): `-` (`dash`), `\` (`down`), and `/` (`up`). -/
inductive SpceCell : Type
  | dash
  | down
  | up
  deriving DecidableEq

/-- A feasible horizontal/vertical cut-decomposition tree of an $r \times c$ SPCE ASCII grid
(`main.tex:755–763`), where horizontal cuts (`hcut`) never split a binary swap and vertical cuts
(`vcut`) split between columns. -/
inductive SpceCut : ℕ → ℕ → Type
  | id : SpceCut 1 1
  | swap : SpceCut 2 1
  | hcut {r₁ r₂ c : ℕ} (top : SpceCut r₁ c) (bot : SpceCut r₂ c) : SpceCut (r₁ + r₂) c
  | vcut {r c₁ c₂ : ℕ} (left : SpceCut r c₁) (right : SpceCut r c₂) : SpceCut r (c₁ + c₂)

namespace SpceCut

/-- Extract a simplified permutation circuit in $\mathbf{Perm}(r)$ from an $r \times c$ cut tree
(`main.tex:762`). -/
@[expose]
def toPerm : {r c : ℕ} → SpceCut r c → Perm r
  | _, _, .id => .id
  | _, _, .swap => .swap
  | _, _, .hcut top bot => .par top.toPerm bot.toPerm
  | _, _, .vcut left right => .seq left.toPerm right.toPerm

/-- Render an $r \times c$ cut tree as its underlying rectangular ASCII grid
`Fin r → Fin c → SpceCell` (`main.tex:755`). -/
@[expose]
def toGrid : {r c : ℕ} → SpceCut r c → Fin r → Fin c → SpceCell
  | _, _, .id, _, _ => .dash
  | _, _, .swap, i, _ => if i.val = 0 then .down else .up
  | _, _, .hcut (r₁ := r₁) top bot, i, j =>
    if h : i.val < r₁ then top.toGrid ⟨i.val, h⟩ j
    else bot.toGrid ⟨i.val - r₁, by omega⟩ j
  | _, _, .vcut (c₁ := c₁) left right, i, j =>
    if h : j.val < c₁ then left.toGrid i ⟨j.val, h⟩
    else right.toGrid i ⟨j.val - c₁, by omega⟩

/-- Boundary validity of every rendered SPCE grid: `down` never appears on the bottom row and `up`
never appears on the top row. -/
theorem grid_valid {r c : ℕ} (t : SpceCut r c) (i : Fin r) (j : Fin c) :
    (t.toGrid i j = .down → i.val + 1 < r) ∧ (t.toGrid i j = .up → 0 < i.val) := by
  induction t with
  | id =>
    simp [toGrid]
  | swap =>
    match i with
    | ⟨0, _⟩ => simp [toGrid]
    | ⟨1, _⟩ => simp [toGrid]
  | @hcut r₁ r₂ c top bot iht ihb =>
    simp only [toGrid]
    split_ifs with hlt
    · obtain ⟨hd, hu⟩ := iht ⟨i.val, hlt⟩ j
      dsimp only at hd hu
      exact ⟨fun h ↦ by have := hd h; omega, fun h ↦ hu h⟩
    · obtain ⟨hd, hu⟩ := ihb ⟨i.val - r₁, by omega⟩ j
      dsimp only at hd hu
      exact ⟨fun h ↦ by have := hd h; omega, fun h ↦ by have := hu h; omega⟩
  | @vcut r c₁ c₂ left right ihl ihr =>
    simp only [toGrid]
    split_ifs with hlt
    · exact ihl i ⟨j.val, hlt⟩
    · exact ihr i ⟨j.val - c₁, by omega⟩

end SpceCut

/-- Single-column wire step on an $r$-wire SPCE ASCII grid column: `-` keeps the wire fixed,
`\` moves it one row down, and `/` moves it one row up. -/
@[expose]
def spceColStep {r : ℕ} (col : Fin r → SpceCell) (i : Fin r) : Fin r :=
  match col i with
  | .dash => i
  | .down => if h : i.val + 1 < r then ⟨i.val + 1, h⟩ else i
  | .up => if _ : 0 < i.val then ⟨i.val - 1, by omega⟩ else i

/-- Trace an input wire `i : Fin r` across the first `k` columns of an $r \times c$ ASCII grid. -/
@[expose]
def spceGridTraceAux {r c : ℕ} (g : Fin r → Fin c → SpceCell) :
    (k : ℕ) → k ≤ c → Fin r → Fin r
  | 0, _, i => i
  | k + 1, hk, i => spceColStep (fun row ↦ g row ⟨k, by omega⟩) (spceGridTraceAux g k (by omega) i)

/-- Full wire trace across all `c` columns of an $r \times c$ SPCE ASCII grid. -/
@[expose]
def spceGridTrace {r c : ℕ} (g : Fin r → Fin c → SpceCell) (i : Fin r) : Fin r :=
  spceGridTraceAux g c (le_refl c) i

private theorem spceGridTraceAux_hcut {r₁ r₂ c : ℕ} (top : SpceCut r₁ c) (bot : SpceCut r₂ c)
    (k : ℕ) (hk : k ≤ c) (i : Fin (r₁ + r₂)) :
    (spceGridTraceAux (SpceCut.hcut top bot).toGrid k hk i).val =
      if h : i.val < r₁ then (spceGridTraceAux top.toGrid k hk ⟨i.val, h⟩).val
      else r₁ + (spceGridTraceAux bot.toGrid k hk ⟨i.val - r₁, by omega⟩).val := by
  induction k with
  | zero =>
    simp only [spceGridTraceAux]
    split_ifs <;> omega
  | succ k ih =>
    simp only [spceGridTraceAux]
    set p := spceGridTraceAux (SpceCut.hcut top bot).toGrid k (by omega) i
    have hp := ih (by omega)
    by_cases hi : i.val < r₁
    · simp only [hi, ↓reduceDIte] at hp ⊢
      set q := spceGridTraceAux top.toGrid k (by omega) ⟨i.val, hi⟩
      have hplt : p.val < r₁ := by rw [hp]; exact q.isLt
      have hpeq : (⟨p.val, hplt⟩ : Fin r₁) = q := Fin.ext hp
      simp only [spceColStep, SpceCut.toGrid, hplt, ↓reduceDIte, hpeq]
      obtain ⟨hd, hu⟩ := top.grid_valid q ⟨k, by omega⟩
      cases hcell : top.toGrid q ⟨k, by omega⟩ with
      | dash => exact hp
      | down =>
        have hq : q.val + 1 < r₁ := hd hcell
        simp only [show p.val + 1 < r₁ + r₂ by omega, hq, ↓reduceDIte]
        omega
      | up =>
        have hq : 0 < q.val := hu hcell
        simp only [show 0 < p.val by omega, hq, ↓reduceDIte]
        omega
    · simp only [hi, ↓reduceDIte] at hp ⊢
      set q := spceGridTraceAux bot.toGrid k (by omega) ⟨i.val - r₁, by omega⟩
      have hpge : ¬ (p.val < r₁) := by omega
      have hpeq : (⟨p.val - r₁, by omega⟩ : Fin r₂) = q := Fin.ext (by dsimp only; omega)
      simp only [spceColStep, SpceCut.toGrid, hpge, ↓reduceDIte, hpeq]
      obtain ⟨hd, hu⟩ := bot.grid_valid q ⟨k, by omega⟩
      cases hcell : bot.toGrid q ⟨k, by omega⟩ with
      | dash => exact hp
      | down =>
        have hq : q.val + 1 < r₂ := hd hcell
        simp only [show p.val + 1 < r₁ + r₂ by omega, hq, ↓reduceDIte]
        omega
      | up =>
        have hq : 0 < q.val := hu hcell
        simp only [show 0 < p.val by omega, hq, ↓reduceDIte]
        omega

private theorem spceGridTraceAux_vcut_left {r c₁ c₂ : ℕ}
    (left : SpceCut r c₁) (right : SpceCut r c₂) (k : ℕ) (hk : k ≤ c₁) (i : Fin r) :
    spceGridTraceAux (SpceCut.vcut left right).toGrid k (by omega) i =
      spceGridTraceAux left.toGrid k hk i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [spceGridTraceAux]
    rw [ih (by omega)]
    simp only [spceColStep, SpceCut.toGrid, show k < c₁ by omega, ↓reduceDIte]

private theorem spceGridTraceAux_vcut_right {r c₁ c₂ : ℕ}
    (left : SpceCut r c₁) (right : SpceCut r c₂) (k : ℕ) (hk : k ≤ c₂) (i : Fin r) :
    spceGridTraceAux (SpceCut.vcut left right).toGrid (c₁ + k) (by omega) i =
      spceGridTraceAux right.toGrid k hk (spceGridTrace left.toGrid i) := by
  induction k with
  | zero =>
    exact spceGridTraceAux_vcut_left left right c₁ (le_refl c₁) i
  | succ k ih =>
    have hstep :
        spceGridTraceAux (SpceCut.vcut left right).toGrid (c₁ + (k + 1)) (by omega) i =
          spceColStep (fun row ↦ (SpceCut.vcut left right).toGrid row ⟨c₁ + k, by omega⟩)
            (spceGridTraceAux (SpceCut.vcut left right).toGrid (c₁ + k) (by omega) i) := rfl
    rw [hstep, ih (by omega)]
    simp only [spceGridTraceAux, spceColStep, SpceCut.toGrid,
      show ¬ (c₁ + k < c₁) by omega, ↓reduceDIte]
    have hidx : (⟨c₁ + k - c₁, by omega⟩ : Fin c₂) = ⟨k, by omega⟩ := by ext; simp
    rw [hidx]

/-- Exact semantic agreement between cut-tree term extraction and ASCII grid wire tracing:
for every cut tree `t : SpceCut r c` and wire `i : Fin r`,
`t.toPerm.toPerm i = spceGridTrace t.toGrid i`. -/
theorem SpceCut.toPerm_eq_gridTrace {r c : ℕ} (t : SpceCut r c) (i : Fin r) :
    t.toPerm.toPerm i = spceGridTrace t.toGrid i := by
  induction t with
  | id =>
    ext
    simp [toPerm, Perm.toPerm_id, spceGridTrace, spceGridTraceAux, spceColStep, toGrid]
  | swap =>
    ext
    simp only [toPerm, Perm.toPerm_swap, spceGridTrace, spceGridTraceAux, spceColStep, toGrid]
    rw [blockSwap_val]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  | @hcut r₁ r₂ c top bot iht ihb =>
    ext
    simp only [toPerm, Perm.toPerm_par, parEquiv_val]
    rw [spceGridTrace, spceGridTraceAux_hcut top bot c (le_refl c) i]
    by_cases h : i.val < r₁
    · simp only [h, ↓reduceDIte, iht ⟨i.val, h⟩, spceGridTrace]
    · simp only [h, ↓reduceDIte, ihb ⟨i.val - r₁, by omega⟩, spceGridTrace]
  | @vcut r c₁ c₂ left right ihl ihr =>
    simp only [toPerm, Perm.toPerm_seq, Equiv.trans_apply, ihl, ihr]
    exact (spceGridTraceAux_vcut_right left right c₂ (le_refl c₂) i).symm

/-- Cut-translation invariance (Section 4.1, `main.tex:762, 976`): any two feasible cut-tree
decompositions of the same rectangular SPCE ASCII grid produce diagrammatically equivalent terms
in both $\mathbf{Perm}$ (`PermEquiv`) and `Enc2` (`Enc2Equiv`). -/
theorem spceCut_translation_invariant {r c : ℕ} (t₁ t₂ : SpceCut r c)
    (hgrid : t₁.toGrid = t₂.toGrid) :
    PermEquiv t₁.toPerm t₂.toPerm ∧
      Enc2Equiv (SpceTerm.ofPerm t₁.toPerm) (SpceTerm.ofPerm t₂.toPerm) := by
  have hp : PermEquiv t₁.toPerm t₂.toPerm := by
    rw [spce_complete]
    ext i
    rw [t₁.toPerm_eq_gridTrace, t₂.toPerm_eq_gridTrace, hgrid]
  exact ⟨hp, Enc2Equiv.of_permEquiv hp⟩

/-- Soundness of the four local rectangular subgrid rewrites applied by `main_SPCE.py`
(`main.tex:760`): `(idid)` (`1×2 ↔ 1×1`), `(idswap)` (`2×2 ↔ 2×1`), `(inv)` (`2×2 ↔ 2×1`),
and `(yaba)` (`3×3 ↔ 3×3`). -/
theorem spce_subgrid_rewrites_sound :
    PermEquiv (SpceCut.vcut .id .id).toPerm SpceCut.id.toPerm ∧
    PermEquiv (SpceCut.vcut (.hcut .id .id) .swap).toPerm SpceCut.swap.toPerm ∧
    PermEquiv (SpceCut.vcut .swap .swap).toPerm (SpceCut.hcut .id .id).toPerm ∧
    PermEquiv
      (SpceCut.vcut (r := 3) (.hcut .swap .id)
        (SpceCut.vcut (r := 3) (.hcut .id .swap) (.hcut .swap .id))).toPerm
      (SpceCut.vcut (r := 3) (.hcut .id .swap)
        (SpceCut.vcut (r := 3) (.hcut .swap .id) (.hcut .id .swap))).toPerm :=
  ⟨.idid, .idswap, .inv, .yaba⟩

/-! ### Concrete Paper Examples (Section 4, Figures 6–7, 9, 10, 11–12) -/

/-- Left $3 \times 5$ SPCE cut tree from Figure 6 / Figure 7 (`fig:spce_c1_script`,
`main.tex:734–739`): five columns $(\sigma \otimes \mathrm{id})$, $(\mathrm{id} \otimes \sigma)$,
$(\sigma \otimes \mathrm{id})$, $(\sigma \otimes \mathrm{id})$, $(\mathrm{id} \otimes \sigma)$. -/
@[expose]
def fig7Cut1 : SpceCut 3 5 :=
  .vcut (r := 3) (.hcut .swap .id)
    (.vcut (r := 3) (.hcut .id .swap)
      (.vcut (r := 3) (.hcut .swap .id)
        (.vcut (r := 3) (.hcut .swap .id) (.hcut .id .swap))))

/-- Right $3 \times 6$ SPCE cut tree from Figure 6 / Figure 7 (`fig:spce_c2_script`,
`main.tex:743–748`): six columns $(\mathrm{id} \otimes \sigma)$, $(\sigma \otimes \mathrm{id})$,
$(\sigma \otimes \mathrm{id})$, $(\mathrm{id} \otimes \sigma)$,
$((\mathrm{id} \otimes \mathrm{id}) \otimes \mathrm{id})$, $(\sigma \otimes \mathrm{id})$. -/
@[expose]
def fig7Cut2 : SpceCut 3 6 :=
  .vcut (r := 3) (.hcut .id .swap)
    (.vcut (r := 3) (.hcut .swap .id)
      (.vcut (r := 3) (.hcut .swap .id)
        (.vcut (r := 3) (.hcut .id .swap)
          (.vcut (r := 3) (.hcut (.hcut .id .id) .id) (.hcut .swap .id)))))

/-- Verification of Figure 6 / Figure 7 (`main.tex:733–749`): the $3 \times 5$ and $3 \times 6$
SPCE circuits are equivalent in $\mathbf{Perm}(3)$, equivalent to $\sigma \otimes \mathrm{id}$,
and semantically equal across all `Enc2Model` models. -/
theorem fig7_spce_equiv :
    PermEquiv fig7Cut1.toPerm fig7Cut2.toPerm ∧
    PermEquiv fig7Cut1.toPerm (Perm.par Perm.swap Perm.id) ∧
    (∀ ℳ : Enc2Model,
      ℳ.eval (SpceTerm.ofPerm fig7Cut1.toPerm) = ℳ.eval (SpceTerm.ofPerm fig7Cut2.toPerm)) := by
  have h12 : PermEquiv fig7Cut1.toPerm fig7Cut2.toPerm := by decide
  have h1s : PermEquiv fig7Cut1.toPerm (Perm.par Perm.swap Perm.id) := by decide
  refine ⟨h12, h1s, fun ℳ ↦ ℳ.eval_eq_of_enc2Equiv (Enc2Equiv.of_permEquiv h12)⟩

/-- Verification of Figure 9 (`fig:pce_patterns`, `main.tex:804–857`): the PCE `(inv)` pattern for
$\sigma_{2, 1}$ and the PCE `(sym)` decomposition pattern for $\sigma_{2, 2}$. -/
theorem fig9_pce_patterns_equiv :
    CircEquiv (S := emptySignature.{u})
      (Circ.seq (Circ.swap 2 1) (Circ.swap 1 2) rfl)
      (Circ.seq (Circ.id 3) (Circ.id 3) rfl) ∧
    CircEquiv (S := emptySignature.{u})
      (Circ.swap 2 2)
      (Circ.seq
        (Circ.seq
          (Circ.par (Circ.id 1) (Circ.par (Circ.swap 1 1) (Circ.id 1)))
          (Circ.par (Circ.swap 1 1) (Circ.swap 1 1))
          rfl)
        (Circ.par (Circ.id 1) (Circ.par (Circ.swap 1 1) (Circ.id 1)))
        rfl) := by
  exact ⟨.trans (.inv 2 1) (.symm (.seqid_left (Circ.id 3))), .sym 1 1 1 1⟩

/-- Helper to build a sequential chain of square $5$-wire PCE circuits. -/
@[expose]
def pceChain5 : List (Circ emptySignature.{u} 5 5) → Circ emptySignature.{u} 5 5
  | [] => .id 5
  | [c] => c
  | c :: cs => .seq c (pceChain5 cs) rfl

/-- Left $5 \times 9$ PCE circuit from Figure 10 (`fig:pce_circuits`, `main.tex:867–873`). -/
@[expose]
def fig10Circ1 : Circ emptySignature.{u} 5 5 :=
  pceChain5
    [ .id 5,
      .par (.swap 1 2) (.id 2),
      .id 5,
      .par (.id 2) (.par (.swap 1 1) (.id 1)),
      .par (.swap 2 1) (.id 2),
      .par (.id 1) (.par (.swap 1 1) (.id 2)),
      .par (.swap 1 1) (.par (.swap 1 1) (.id 1)),
      .par (.id 1) (.par (.swap 1 1) (.id 2)),
      .id 5 ]

/-- Right $5 \times 8$ PCE circuit from Figure 10 (`fig:pce_circuits`, `main.tex:877–883`). -/
@[expose]
def fig10Circ2 : Circ emptySignature.{u} 5 5 :=
  pceChain5
    [ .id 5,
      .par (.swap 1 2) (.id 2),
      .par (.swap 1 1) (.id 3),
      .par (.swap 1 1) (.par (.swap 1 1) (.id 1)),
      .par (.swap 2 1) (.id 2),
      .id 5,
      .par (.swap 2 2) (.id 1),
      .id 5 ]

/-- Verification of Figure 10 (`fig:pce_circuits`, `main.tex:863–887`): the $5 \times 9$ and
$5 \times 8$ PCE circuits induce the exact same permutation `[1, 3, 0, 2, 4]` on `Fin 5` and are
diagrammatically equivalent in $\mathbf{Circ}_\varnothing(5, 5)$. -/
theorem fig10_pce_equiv :
    CircEquiv (fig10Circ1.{u}) (fig10Circ2.{u}) ∧
    (pcePerm (fig10Circ1.{u}) ⟨0, by omega⟩).val = 1 ∧
    (pcePerm (fig10Circ1.{u}) ⟨1, by omega⟩).val = 3 ∧
    (pcePerm (fig10Circ1.{u}) ⟨2, by omega⟩).val = 0 ∧
    (pcePerm (fig10Circ1.{u}) ⟨3, by omega⟩).val = 2 ∧
    (pcePerm (fig10Circ1.{u}) ⟨4, by omega⟩).val = 4 := by
  have heq : CircEquiv (fig10Circ1.{u}) (fig10Circ2.{u}) := by decide
  refine ⟨heq, by decide, by decide, by decide, by decide, by decide⟩

/-- Section 4.2 identity re-decomposition rule (`main.tex:890`): any two parallel decompositions
of the same total identity wire count are equivalent, in particular
$\mathrm{id}_2 \otimes \mathrm{id}_3 = \mathrm{id}_5 = \mathrm{id}_1 \otimes \mathrm{id}_4$. -/
theorem pce_id_decomp_equiv (S : CircuitSignature.{u}) {a b c d : ℕ} (h : a + b = c + d) :
    CircEquiv (S := S) (Circ.par (Circ.id a) (Circ.id b)) (Circ.par (Circ.id c) (Circ.id d)) := by
  have hcast : CircEquiv (S := S) (Circ.id (a + b)) (Circ.id (c + d)) := by
    rw [h]; exact .refl _
  exact .trans (.sum a b) (.trans hcast (.symm (.sum c d)))

/-- Explicit numerical instance from Section 4.2 (`main.tex:890`):
$\mathrm{id}_2 \otimes \mathrm{id}_3 = \mathrm{id}_5 = \mathrm{id}_1 \otimes \mathrm{id}_4$. -/
theorem pce_id_decomp_example (S : CircuitSignature.{u}) :
    CircEquiv (S := S) (Circ.par (Circ.id 2) (Circ.id 3)) (Circ.id 5) ∧
    CircEquiv (S := S) (Circ.id 5) (Circ.par (Circ.id 1) (Circ.id 4)) :=
  ⟨.sum 2 3, .symm (.sum 1 4)⟩

/-- Generator names appearing in Figures 11–12 (`main.tex:911–963`): Hadamard `H : 1 → 1` and
custom generator `Gen1 : 1 → 2`. -/
inductive Fig12Gen : Type
  | H
  | Gen1
  deriving DecidableEq

/-- Compact $2 \to 3$ CE circuit from Figures 11–12 (`fig:ce_c1`, `main.tex:934–942`):
$(\mathrm{id}_1 \otimes H) \fatsemi (\mathrm{id}_1 \otimes \mathrm{Gen1})$. -/
@[expose]
def fig12Compact : Circ (taggedSignature Fig12Gen) 2 3 :=
  Circ.seq
    (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.H, 1, 1)))
    (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.Gen1, 1, 2)))
    rfl

/-- Extended $2 \to 3$ CE circuit from Figures 11–12 (`fig:ce_c2`, `main.tex:946–958`):
$(\mathrm{id}_1 \otimes \mathrm{id}_1) \fatsemi (\mathrm{id}_1 \otimes H) \fatsemi
(\mathrm{id}_1 \otimes \mathrm{id}_1) \fatsemi (\mathrm{id}_1 \otimes \mathrm{Gen1})$. -/
@[expose]
def fig12Extended : Circ (taggedSignature Fig12Gen) 2 3 :=
  Circ.seq
    (Circ.seq
      (Circ.seq
        (Circ.par (Circ.id 1) (Circ.id 1))
        (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.H, 1, 1)))
        rfl)
      (Circ.par (Circ.id 1) (Circ.id 1))
      rfl)
    (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.Gen1, 1, 2)))
    rfl

/-- Verification of Figures 11–12 (`main.tex:911–963`): the compact and extended $2 \to 3$ CE
circuits are diagrammatically equivalent in $\mathbf{Circ}_\Sigma(2, 3)$ and semantically equal
in every `Enc1Model Fig12Gen`. -/
theorem fig12_ce_equiv :
    CircEquiv fig12Compact fig12Extended ∧
    Enc1Equiv (EncTerm.ofCirc fig12Compact) (EncTerm.ofCirc fig12Extended) ∧
    (∀ ℳ : Enc1Model Fig12Gen,
      ℳ.eval (EncTerm.ofCirc fig12Compact) = ℳ.eval (EncTerm.ofCirc fig12Extended)) := by
  have h1 : CircEquiv (S := taggedSignature Fig12Gen)
      (Circ.seq (Circ.par (Circ.id 1) (Circ.id 1))
        (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.H, 1, 1))) rfl)
      (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.H, 1, 1))) :=
    .trans (.seq_congr rfl rfl (.sum 1 1) (.refl _)) (.seqid_left _)
  have h2 : CircEquiv (S := taggedSignature Fig12Gen)
      (Circ.seq
        (Circ.seq (Circ.par (Circ.id 1) (Circ.id 1))
          (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.H, 1, 1))) rfl)
        (Circ.par (Circ.id 1) (Circ.id 1)) rfl)
      (Circ.par (Circ.id 1) (Circ.gen (S := taggedSignature Fig12Gen) (.H, 1, 1))) :=
    .trans (.seq_congr rfl rfl h1 (.sum 1 1)) (.seqid_right _)
  have hc : CircEquiv fig12Compact fig12Extended :=
    .symm (.seq_congr rfl rfl h2 (.refl _))
  have he : Enc1Equiv (EncTerm.ofCirc fig12Compact) (EncTerm.ofCirc fig12Extended) :=
    Enc1Equiv.of_circEquiv hc
  exact ⟨hc, he, fun ℳ ↦ ℳ.eval_eq_of_enc1Equiv he⟩

/-! ### Unconditional Non-Degenerate Domain Witnesses -/

/-- Unconditional non-degenerate domain witness exercising the Clifford signature
(`main.tex:903`), the symmetric monoidal category `CircObj cliffordSignature`, and non-trivial
morphism separation ($\sigma_{1, 1} \neq \mathrm{id}_2$). -/
theorem clifford_nondegenerate_witness :
    ∃ (f g : Circ cliffordSignature 2 2),
      f = Circ.seq (Circ.par (Circ.gen (S := cliffordSignature) CliffordGen.H)
            (Circ.gen (S := cliffordSignature) CliffordGen.S))
          (Circ.gen (S := cliffordSignature) CliffordGen.CNOT) rfl ∧
      g = Circ.swap 1 1 ∧
      ¬ CircEquiv g (Circ.id 2) := by
  refine ⟨Circ.seq (Circ.par (Circ.gen (S := cliffordSignature) CliffordGen.H)
            (Circ.gen (S := cliffordSignature) CliffordGen.S))
          (Circ.gen (S := cliffordSignature) CliffordGen.CNOT) rfl,
    Circ.swap 1 1, rfl, rfl, ?_⟩
  intro h
  have h0 : CircEquiv (Circ.swap (S := emptySignature.{0}) 1 1) (Circ.id 2) :=
    CircEquiv.ofEmpty_iff.mp h
  have hp := pcePerm_of_circEquiv h0
  have hval := congrArg (fun e : Equiv.Perm (Fin 2) ↦ (e ⟨0, by omega⟩).val) hp
  simp only [pcePerm_swap, pcePerm_id, Equiv.refl_apply] at hval
  rw [blockSwap_val] at hval
  simp at hval

end Papers.arxiv_2608_27087

end
