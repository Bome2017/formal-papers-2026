module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import Mathlib.Data.Fintype.Prod

/-!
# Core Definitions: $k$-Circuits, Divisibility, and Oriented Link Angles

Foundational definitions and structural lemmas for Jens Harlander and Maizie Quatrone,
*Circuit Decompositions for Triangulations of Surfaces* (`arXiv:2609.02701`), formalized in Lean 4
under standard Lean axioms:

- Cyclic vertex sequences, $k$-circuits, $k$-circuit decompositions, and Euler $k$-circuits
  (Definition 1).
- $k$-valency $\mathrm{val}_k(v)$ and $m$-divisibility in dimension $k$, together with the proof
  that every $k$-circuit decomposition implies $(k + 1)$-divisibility (Proposition 1).
- Combinatorial orientations on closed surface triangulations, positively oriented cyclic
  vertex-link enumerations, and interior link angles $\theta(e_1 e_2)$ modulo $3$ with backtrack
  and triangle-rerouting identities.

## Main declarations

- `CyclicVertexSeq`, `CyclicVertexSeq.window`: cyclic sequences of vertices and their $(k + 1)$-step
  sliding windows.
- `IsKCircuit`, `IsKCircuitDecomposition`, `IsEulerKCircuit`: $k$-circuits, $k$-circuit
  decompositions, and Euler $k$-circuits in an `AbstractSimplicialComplex`.
- `valency`, `IsDivisibleInDim`, `IsKCircuitDecomposition.isDivisibleInDim_succ`: $k$-valency,
  $m$-divisibility, and Proposition 1.
- `IsCombOrientation`, `IsOrientedLinkEnum`, `exists_isOrientedLinkEnum`: oriented cyclic vertex
  links.
- `orientedEdgeAngle`, `orientedEdgeAngleMod3`, `orientedEdgeAngle_self`,
  `orientedEdgeAngle_add_symm`, `orientedEdgeAngle_triangle_reroute`: link-edge angles and their
  elementary combinatorial identities.

## Source correspondence

- Definition 1 (`main.tex`, lines 39--41):
  `CyclicVertexSeq`, `IsKCircuit`, `IsKCircuitDecomposition`, `IsEulerKCircuit`.
- $k$-valency, $m$-divisibility, and Proposition 1 (`main.tex`,
  lines 57--65): `valency`, `IsDivisibleInDim`, `IsKCircuitDecomposition.isDivisibleInDim_succ`.
- Link orientation and interior angles (`main.tex`,
  lines 91--98, 105--125): `IsCombOrientation`, `IsOrientedLinkEnum`, `orientedEdgeAngle`,
  `orientedEdgeAngleMod3`.

## Formalization notes

- In `main.tex` (line 97), $\theta([u, v][v, w])$ is described as
  counting link edges clockwise from $w$ to $u$ (matching the right-side triangle rerouting formula
  on line 122), whereas Definition 2 (line 147, increasing labels in the orientation direction)
  combined with Lemma 4's step identity $\lambda(e_{i+1}) \equiv \lambda(e_i) + \theta(e_i e_{i+1})
  \pmod 3$ (line 254) uses the forward orientation count from $u$ to $w$; `orientedEdgeAngle`
  adopts this forward orientation count (negating $\theta \pmod 3$, which leaves $\theta = 0$ and
  all theorem statements invariant).
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Cyclic Vertex Sequences and $k$-Circuit Decompositions (Definition 1) -/

section Circuits

variable {ι : Type*}

/-- A nonempty cyclic sequence of vertices $v_0 v_1 \dots v_{n-1}$ in `ι` of length `len > 0`. -/
@[ext]
structure CyclicVertexSeq (ι : Type*) where
  /-- Number of entries in the cyclic sequence. -/
  len : ℕ
  /-- Positivity of the sequence length. -/
  len_pos : 0 < len
  /-- The $i$-th vertex of the cyclic sequence. -/
  vert : Fin len → ι

namespace CyclicVertexSeq

/-- Modular index advance along a cyclic vertex sequence. -/
@[expose] def step (c : CyclicVertexSeq ι) (i : Fin c.len) (r : ℕ) : Fin c.len :=
  ⟨(i.val + r) % c.len, Nat.mod_lt _ c.len_pos⟩

@[simp, grind =]
theorem step_val (c : CyclicVertexSeq ι) (i : Fin c.len) (r : ℕ) :
    (c.step i r).val = (i.val + r) % c.len := rfl

@[simp]
theorem step_zero (c : CyclicVertexSeq ι) (i : Fin c.len) : c.step i 0 = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

theorem step_add (c : CyclicVertexSeq ι) (i : Fin c.len) (r s : ℕ) :
    c.step (c.step i r) s = c.step i (r + s) :=
  Fin.ext (by simp only [step_val, Nat.mod_add_mod, add_assoc])

/-- The $(k + 1)$-vertex sliding window $\{v_i, v_{i+1}, \dots, v_{i+k}\}$ starting at index `i`
(indexed modulo `c.len`). -/
noncomputable def window (c : CyclicVertexSeq ι) (k : ℕ) (i : Fin c.len) : Finset ι := by
  classical
  exact (Finset.range (k + 1)).image (fun r ↦ c.vert (c.step i r))

theorem window_def (c : CyclicVertexSeq ι) (k : ℕ) (i : Fin c.len) [DecidableEq ι] :
    c.window k i = (Finset.range (k + 1)).image (fun r ↦ c.vert (c.step i r)) := by
  classical
  ext x; simp [window]

@[simp, grind =]
theorem mem_window_iff (c : CyclicVertexSeq ι) (k : ℕ) (i : Fin c.len) (x : ι) :
    x ∈ c.window k i ↔ ∃ r < k + 1, c.vert (c.step i r) = x := by
  classical
  simp [window]

theorem vert_step_mem_window (c : CyclicVertexSeq ι) (k : ℕ) (i : Fin c.len) {r : ℕ}
    (hr : r < k + 1) : c.vert (c.step i r) ∈ c.window k i :=
  (c.mem_window_iff k i _).mpr ⟨r, hr, rfl⟩

/-- Reversal of a cyclic vertex sequence. -/
@[expose] def reverse (c : CyclicVertexSeq ι) : CyclicVertexSeq ι where
  len := c.len
  len_pos := c.len_pos
  vert i := c.vert ⟨c.len - 1 - i.val, by omega⟩

@[simp, grind =]
theorem reverse_len (c : CyclicVertexSeq ι) : c.reverse.len = c.len := rfl

@[simp, grind =]
theorem reverse_vert (c : CyclicVertexSeq ι) (i : Fin c.len) :
    c.reverse.vert i = c.vert ⟨c.len - 1 - i.val, by omega⟩ := rfl

@[simp]
theorem reverse_reverse (c : CyclicVertexSeq ι) : c.reverse.reverse = c := by
  refine CyclicVertexSeq.ext rfl (Function.hfunext rfl fun i j hij ↦ ?_)
  cases hij
  simp only [heq_eq_eq]
  have hi : i.val < c.len := i.isLt
  exact congrArg c.vert (Fin.ext (by change c.len - 1 - (c.len - 1 - i.val) = i.val; omega))

end CyclicVertexSeq

/-- A cyclic vertex sequence `c` is a **$k$-circuit** in `K` (Definition 1) if $\dim K \ge k$,
every $(k + 1)$ adjacent terms form a $k$-simplex of `K`, and no $k$-simplex occurs more than once
among the sliding windows of `c`. -/
def IsKCircuit (K : AbstractSimplicialComplex ι) (k : ℕ) (c : CyclicVertexSeq ι) : Prop :=
  ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension ∧
    (∀ i : Fin c.len, c.window k i ∈ K ∧ (c.window k i).card = k + 1) ∧
    Function.Injective (c.window k)

theorem isKCircuit_def (K : AbstractSimplicialComplex ι) (k : ℕ) (c : CyclicVertexSeq ι) :
    IsKCircuit K k c ↔
      ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension ∧
        (∀ i : Fin c.len, c.window k i ∈ K ∧ (c.window k i).card = k + 1) ∧
        Function.Injective (c.window k) := by rfl

@[simp, grind =]
theorem isKCircuit_iff {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι} :
    IsKCircuit K k c ↔
      ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension ∧
        (∀ i : Fin c.len, c.window k i ∈ K ∧ (c.window k i).card = k + 1) ∧
        Function.Injective (c.window k) := by rfl

theorem IsKCircuit.dim_ge {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι}
    (hc : IsKCircuit K k c) : ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension := hc.1

theorem IsKCircuit.window_mem {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι}
    (hc : IsKCircuit K k c) (i : Fin c.len) : c.window k i ∈ K := (hc.2.1 i).1

theorem IsKCircuit.window_card {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι}
    (hc : IsKCircuit K k c) (i : Fin c.len) : (c.window k i).card = k + 1 := (hc.2.1 i).2

theorem IsKCircuit.window_injective {K : AbstractSimplicialComplex ι} {k : ℕ}
    {c : CyclicVertexSeq ι} (hc : IsKCircuit K k c) : Function.Injective (c.window k) := hc.2.2

/-- Within any single window of length `k + 1` in a $k$-circuit, the `k + 1` entries are pairwise
distinct, which also forces `k + 1 ≤ c.len`. -/
theorem IsKCircuit.step_injOn {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι}
    (hc : IsKCircuit K k c) (i : Fin c.len) :
    Set.InjOn (fun r : ℕ ↦ c.vert (c.step i r)) {r : ℕ | r < k + 1} := by
  classical
  have hcard : ((Finset.range (k + 1)).image (fun r ↦ c.vert (c.step i r))).card =
      (Finset.range (k + 1)).card := by
    rw [← c.window_def, hc.window_card i, Finset.card_range]
  intro r hr s hs hrs
  have hmemr : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr hr
  have hmems : s ∈ Finset.range (k + 1) := Finset.mem_range.mpr hs
  exact Finset.card_image_iff.mp hcard hmemr hmems hrs

theorem IsKCircuit.succ_le_len {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι}
    (hc : IsKCircuit K k c) : k + 1 ≤ c.len := by
  classical
  let i₀ : Fin c.len := ⟨0, c.len_pos⟩
  have hsub : c.window k i₀ ⊆ Finset.univ.image c.vert := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := (c.mem_window_iff k i₀ x).mp hx
    exact Finset.mem_image.mpr ⟨c.step i₀ r, Finset.mem_univ _, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [hc.window_card i₀] at hle
  exact hle.trans (Finset.card_image_le.trans (by simp))

/-- A collection `C` of cyclic vertex sequences is a **$k$-circuit decomposition** of `K`
(Definition 1) if $\dim K \ge k$, every member of `C` is a $k$-circuit in `K`, and every
$k$-simplex of `K` appears in a unique circuit of `C`. -/
def IsKCircuitDecomposition (K : AbstractSimplicialComplex ι) (k : ℕ)
    (C : Set (CyclicVertexSeq ι)) : Prop :=
  ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension ∧
    (∀ c ∈ C, IsKCircuit K k c) ∧
    ∀ σ : Finset ι, σ ∈ K → σ.card = k + 1 → ∃! c ∈ C, σ ∈ Set.range (c.window k)

theorem isKCircuitDecomposition_def (K : AbstractSimplicialComplex ι) (k : ℕ)
    (C : Set (CyclicVertexSeq ι)) :
    IsKCircuitDecomposition K k C ↔
      ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension ∧
        (∀ c ∈ C, IsKCircuit K k c) ∧
        ∀ σ : Finset ι, σ ∈ K → σ.card = k + 1 → ∃! c ∈ C, σ ∈ Set.range (c.window k) := by
  rfl

@[simp, grind =]
theorem isKCircuitDecomposition_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {C : Set (CyclicVertexSeq ι)} :
    IsKCircuitDecomposition K k C ↔
      ((k : ℕ) : WithBot ℕ∞) ≤ K.dimension ∧
        (∀ c ∈ C, IsKCircuit K k c) ∧
        ∀ σ : Finset ι, σ ∈ K → σ.card = k + 1 → ∃! c ∈ C, σ ∈ Set.range (c.window k) := by
  rfl

/-- A cyclic vertex sequence `c` is an **Euler $k$-circuit** of `K` (Definition 1) if `{c}` is a
single-circuit $k$-circuit decomposition of `K`. -/
def IsEulerKCircuit (K : AbstractSimplicialComplex ι) (k : ℕ) (c : CyclicVertexSeq ι) : Prop :=
  IsKCircuitDecomposition K k {c}

theorem isEulerKCircuit_def (K : AbstractSimplicialComplex ι) (k : ℕ) (c : CyclicVertexSeq ι) :
    IsEulerKCircuit K k c ↔ IsKCircuitDecomposition K k {c} := by rfl

@[simp, grind =]
theorem isEulerKCircuit_iff {K : AbstractSimplicialComplex ι} {k : ℕ} {c : CyclicVertexSeq ι} :
    IsEulerKCircuit K k c ↔ IsKCircuitDecomposition K k {c} := by rfl

theorem isEulerKCircuit_iff_all_simplices {K : AbstractSimplicialComplex ι} {k : ℕ}
    {c : CyclicVertexSeq ι} :
    IsEulerKCircuit K k c ↔
      IsKCircuit K k c ∧ ∀ σ : Finset ι, σ ∈ K → σ.card = k + 1 → σ ∈ Set.range (c.window k) := by
  rw [isEulerKCircuit_iff, isKCircuitDecomposition_iff]
  refine ⟨fun ⟨hdim, hcirc, hall⟩ ↦ ⟨hcirc c rfl, fun σ hσ hcard ↦ ?_⟩,
    fun ⟨hc, hall⟩ ↦ ⟨hc.dim_ge, fun c' hc' ↦ hc' ▸ hc, fun σ hσ hcard ↦
      ⟨c, ⟨rfl, hall σ hσ hcard⟩, fun _ hd ↦ hd.1⟩⟩⟩
  obtain ⟨c', ⟨rfl, hmem⟩, _⟩ := hall σ hσ hcard
  exact hmem

end Circuits

/-! ### 2. $k$-Valency, $m$-Divisibility, and Proposition 1 -/

section ValencyAndDivisibility

variable {ι : Type*}

/-- The **$k$-valency** $\mathrm{val}_k(v)$ at a vertex `v` of `K`: the number of $k$-simplices
of `K` containing `v`. -/
noncomputable def valency (K : AbstractSimplicialComplex ι) (k : ℕ) (v : ι) : ℕ :=
  {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1 ∧ v ∈ σ}.ncard

theorem valency_def (K : AbstractSimplicialComplex ι) (k : ℕ) (v : ι) :
    valency K k v = {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1 ∧ v ∈ σ}.ncard := by rfl

/-- `K` is **$m$-divisible in dimension $k$** if `m` divides `K.valency k v` for every vertex
`v`. -/
def IsDivisibleInDim (K : AbstractSimplicialComplex ι) (m k : ℕ) : Prop :=
  ∀ v : ι, m ∣ valency K k v

theorem isDivisibleInDim_def (K : AbstractSimplicialComplex ι) (m k : ℕ) :
    IsDivisibleInDim K m k ↔ ∀ v : ι, m ∣ valency K k v := by rfl

@[simp, grind =]
theorem isDivisibleInDim_iff {K : AbstractSimplicialComplex ι} {m k : ℕ} :
    IsDivisibleInDim K m k ↔ ∀ v : ι, m ∣ valency K k v := by rfl

private lemma step_back_step (c : CyclicVertexSeq ι) (j : Fin c.len) {r : ℕ} (hr : r < c.len) :
    c.step ⟨(j.val + c.len - r) % c.len, Nat.mod_lt _ c.len_pos⟩ r = j := by
  apply Fin.ext
  simp only [CyclicVertexSeq.step_val]
  rw [Nat.mod_add_mod, show j.val + c.len - r + r = j.val + c.len by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma card_circuit_incident_windows {K : AbstractSimplicialComplex ι} {k : ℕ}
    {c : CyclicVertexSeq ι} (hc : IsKCircuit K k c) (v : ι) :
    ({σ : Finset ι | σ ∈ Set.range (c.window k) ∧ v ∈ σ}).ncard =
      (k + 1) * ({j : Fin c.len | c.vert j = v}).ncard := by
  classical
  have hlen : k + 1 ≤ c.len := hc.succ_le_len
  let S : Finset (Fin c.len) := Finset.univ.filter fun i ↦ v ∈ c.window k i
  let P : Finset (Fin (k + 1) × {j : Fin c.len // c.vert j = v}) := Finset.univ
  let f : Fin (k + 1) × {j : Fin c.len // c.vert j = v} → Fin c.len :=
    fun p ↦ ⟨(p.2.1.val + c.len - p.1.val) % c.len, Nat.mod_lt _ c.len_pos⟩
  have hbij : Set.BijOn f (P : Set _) (S : Set _) := by
    refine ⟨fun p _ ↦ ?_, fun p₁ _ p₂ _ heq ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S]
      refine (c.mem_window_iff k (f p) v).mpr ⟨p.1.val, p.1.isLt, ?_⟩
      rw [step_back_step c p.2.1 (by omega), p.2.2]
    · have hi : f p₁ = f p₂ := heq
      have hv1 : c.vert (c.step (f p₁) p₁.1.val) = v := by
        rw [step_back_step c p₁.2.1 (by omega), p₁.2.2]
      have hv2 : c.vert (c.step (f p₁) p₂.1.val) = v := by
        rw [hi, step_back_step c p₂.2.1 (by omega), p₂.2.2]
      have hr : p₁.1 = p₂.1 := Fin.ext
        (hc.step_injOn (f p₁) p₁.1.isLt p₂.1.isLt (hv1.trans hv2.symm))
      have hj : p₁.2 = p₂.2 := Subtype.ext <| by
        calc p₁.2.1 = c.step (f p₁) p₁.1.val := (step_back_step c p₁.2.1 (by omega)).symm
          _ = c.step (f p₂) p₂.1.val := by rw [hi, hr]
          _ = p₂.2.1 := step_back_step c p₂.2.1 (by omega)
      exact Prod.ext hr hj
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hi
      obtain ⟨r, hr, hrv⟩ := (c.mem_window_iff k i v).mp hi
      refine ⟨(⟨r, hr⟩, ⟨c.step i r, hrv⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only [f]
      rw [CyclicVertexSeq.step_val]
      by_cases hir : i.val + r < c.len
      · rw [Nat.mod_eq_of_lt hir,
          show i.val + r + c.len - r = i.val + c.len by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · have hi_lt : i.val < c.len := i.isLt
        have hr_lt : r < c.len := by omega
        have hsub : (i.val + r) % c.len = i.val + r - c.len := by
          have h1 : i.val + r = (i.val + r - c.len) + c.len := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
        rw [hsub, show i.val + r - c.len + c.len - r = i.val by omega, Nat.mod_eq_of_lt hi_lt]
  have himg : {σ : Finset ι | σ ∈ Set.range (c.window k) ∧ v ∈ σ} =
      c.window k '' (S : Set (Fin c.len)) := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun ⟨⟨i, hi⟩, hv⟩ ↦ ⟨i, hi ▸ hv, hi⟩, fun ⟨i, hv, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hv⟩⟩
  rw [himg, hc.window_injective.injOn.ncard_image, ← hbij.ncard_eq, Set.ncard_coe_finset,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  rfl

/-- **Proposition 1** (`main.tex`, lines 59--61):
If a finite simplicial complex `K` admits a $k$-circuit decomposition, then `K` is
$(k + 1)$-divisible in dimension $k$. -/
theorem IsKCircuitDecomposition.isDivisibleInDim_succ {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {k : ℕ} {C : Set (CyclicVertexSeq ι)}
    (hC : IsKCircuitDecomposition K k C) :
    IsDivisibleInDim K (k + 1) k := by
  classical
  intro v
  let M : Set (Finset ι) := {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1 ∧ v ∈ σ}
  have hMfin : M.Finite := hfin.subset fun _ h ↦ h.1
  let C₀ : Set (CyclicVertexSeq ι) := {c ∈ C | ∃ σ ∈ M, σ ∈ Set.range (c.window k)}
  have hC₀fin : C₀.Finite := by
    let pick : M → CyclicVertexSeq ι := fun σ ↦ (hC.2.2 σ.1 σ.2.1 σ.2.2.1).choose
    have _ : Finite M := hMfin
    refine (Set.finite_range pick).subset fun c ⟨hcC, σ, hσM, hσc⟩ ↦ ?_
    refine ⟨⟨σ, hσM⟩, ?_⟩
    exact ((hC.2.2 σ hσM.1 hσM.2.1).choose_spec.2 c ⟨hcC, hσc⟩).symm
  let _ : Fintype M := hMfin.fintype
  let _ : Fintype C₀ := hC₀fin.fintype
  let C₀Fin : Finset (CyclicVertexSeq ι) := hC₀fin.toFinset
  let piece : CyclicVertexSeq ι → Finset (Finset ι) := fun c ↦
    if hc : c ∈ C then
      Finset.univ.image (fun i : Fin c.len ↦ c.window k i) |>.filter (fun σ ↦ v ∈ σ)
    else ∅
  have hpiece_coe : ∀ c ∈ C₀Fin, (piece c : Set (Finset ι)) =
      {σ : Finset ι | σ ∈ Set.range (c.window k) ∧ v ∈ σ} := by
    intro c hc
    have hcC : c ∈ C := (hC₀fin.mem_toFinset.mp hc).1
    ext σ
    simp only [piece, dite_eq_left hcC, Finset.coe_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, Set.mem_range]
  have hM_eq : hMfin.toFinset = C₀Fin.biUnion piece := by
    ext σ
    rw [hMfin.mem_toFinset, Finset.mem_biUnion]
    refine ⟨fun hσM ↦ ?_, fun ⟨c, hc, hσp⟩ ↦ ?_⟩
    · obtain ⟨c, ⟨hcC, hσc⟩, _⟩ := hC.2.2 σ hσM.1 hσM.2.1
      have hc0 : c ∈ C₀Fin := hC₀fin.mem_toFinset.mpr ⟨hcC, σ, hσM, hσc⟩
      refine ⟨c, hc0, ?_⟩
      rw [← Finset.mem_coe, hpiece_coe c hc0]
      exact ⟨hσc, hσM.2.2⟩
    · have hcC : c ∈ C := (hC₀fin.mem_toFinset.mp hc).1
      rw [← Finset.mem_coe, hpiece_coe c hc] at hσp
      obtain ⟨i, rfl⟩ := hσp.1
      exact ⟨(hC.2.1 c hcC).window_mem i, (hC.2.1 c hcC).window_card i, hσp.2⟩
  have hdisj : (C₀Fin : Set (CyclicVertexSeq ι)).PairwiseDisjoint piece := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (piece c₁) (piece c₂)
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    apply hne
    have hc₁' : c₁ ∈ C := (hC₀fin.mem_toFinset.mp hc₁).1
    have hc₂' : c₂ ∈ C := (hC₀fin.mem_toFinset.mp hc₂).1
    rw [← Finset.mem_coe, hpiece_coe c₁ hc₁] at h₁
    rw [← Finset.mem_coe, hpiece_coe c₂ hc₂] at h₂
    obtain ⟨i, rfl⟩ := h₁.1
    have hσK := (hC.2.1 c₁ hc₁').window_mem i
    have hcard := (hC.2.1 c₁ hc₁').window_card i
    exact ((hC.2.2 _ hσK hcard).choose_spec.2 c₁ ⟨hc₁', ⟨i, rfl⟩⟩).trans
      ((hC.2.2 _ hσK hcard).choose_spec.2 c₂ ⟨hc₂', h₂.1⟩).symm
  rw [valency_def]
  change (k + 1) ∣ M.ncard
  rw [← hMfin.coe_toFinset, Set.ncard_coe_finset, hM_eq, Finset.card_biUnion hdisj]
  refine Finset.dvd_sum fun c hc ↦ ?_
  have hcC : c ∈ C := (hC₀fin.mem_toFinset.mp hc).1
  rw [← Set.ncard_coe_finset, hpiece_coe c hc,
    card_circuit_incident_windows (hC.2.1 c hcC) v]
  exact dvd_mul_right _ _

/-- On a closed surface triangulation, the $2$-valency at `v` equals the number of vertices in
`K.vertexLink v`. -/
theorem valency_two_eq_ncard_vertexLink {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    valency K 2 v = (K.vertexLink v).vertices.ncard := by
  classical
  have hcyc : (K.vertexLink v).IsLinkCycle := isInteriorVertex_iff.mp (hK.isInteriorVertex v)
  obtain ⟨c, hinj, hverts, hadj⟩ := hcyc.exists_cyclic_enum
  let m := (K.vertexLink v).vertices.ncard
  have hm : 3 ≤ m := hcyc.three_le_ncard_vertices
  have hm0 : 0 < m := by omega
  let f : Fin m → Finset ι := fun i ↦ {v, c i, c (cycNext hm0 i)}
  have hmemf : ∀ i : Fin m, f i ∈ K ∧ (f i).card = 3 ∧ v ∈ f i := by
    intro i
    have hadj_i : (K.vertexLink v).oneSkeleton.Adj (c i) (c (cycNext hm0 i)) :=
      (hadj i (cycNext hm0 i)).mpr ((cycAdj_iff_eq_next_or_prev hm0 i _).mpr (Or.inl rfl))
    obtain ⟨hne12, hvn1, hvn2, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hadj_i
    refine ⟨hmem, ?_, Finset.mem_insert_self v _⟩
    rw [Finset.card_insert_of_notMem (by simp [hvn1, hvn2]),
      Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  have himg : {σ : Finset ι | σ ∈ K ∧ σ.card = 3 ∧ v ∈ σ} = Set.range f := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨hσK, hcard, hvσ⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hmemf i⟩
    have her_lk : σ.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvσ, hcard]; omega),
       Finset.notMem_erase v σ, by rwa [Finset.insert_erase hvσ]⟩
    have her_card : (σ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvσ, hcard]
    obtain ⟨x, y, hxy, her_eq⟩ := Finset.card_eq_two.mp her_card
    have hadj_xy : (K.vertexLink v).oneSkeleton.Adj x y :=
      PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hxy, her_eq ▸ her_lk⟩
    obtain ⟨j, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_xy
    obtain ⟨i, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_xy.symm
    rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp ((hadj i j).mp hadj_xy) with rfl | rfl
    · refine ⟨i, ?_⟩
      rw [← Finset.insert_erase hvσ, her_eq]
    · refine ⟨cycPrev hm0 i, ?_⟩
      dsimp only [f]
      rw [cycNext_cycPrev, ← Finset.insert_erase hvσ, her_eq]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hfinj : Function.Injective f := by
    intro i j hij
    have hsub : ({c i, c (cycNext hm0 i)} : Finset ι) = {c j, c (cycNext hm0 j)} := by
      have hi1 := (oneSkeleton_vertexLink_adj_iff.mp
        ((hadj i (cycNext hm0 i)).mpr ((cycAdj_iff_eq_next_or_prev hm0 i _).mpr (Or.inl rfl)))).2
      have hj1 := (oneSkeleton_vertexLink_adj_iff.mp
        ((hadj j (cycNext hm0 j)).mpr ((cycAdj_iff_eq_next_or_prev hm0 j _).mpr (Or.inl rfl)))).2
      have her1 : (f i).erase v = {c i, c (cycNext hm0 i)} := by
        dsimp only [f]
        rw [Finset.erase_insert (by simp [hi1.1, hi1.2.1])]
      have her2 : (f j).erase v = {c j, c (cycNext hm0 j)} := by
        dsimp only [f]
        rw [Finset.erase_insert (by simp [hj1.1, hj1.2.1])]
      rw [← her1, ← her2, hij]
    have hmem1 : c i ∈ ({c j, c (cycNext hm0 j)} : Finset ι) := hsub ▸ by simp
    have hmem2 : c (cycNext hm0 i) ∈ ({c j, c (cycNext hm0 j)} : Finset ι) := hsub ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · exact hinj h1
    · have hi_eq : i = cycNext hm0 j := hinj h1
      rcases hmem2 with h2 | h2
      · exfalso
        have hj_eq : cycNext hm0 i = j := hinj h2
        have hvi := congrArg Fin.val hi_eq
        have hvj := congrArg Fin.val hj_eq
        simp only [cycNext_val] at hvi hvj
        have hi_lt : i.val < m := i.isLt
        have hj_lt : j.val < m := j.isLt
        by_cases hi1 : i.val + 1 < m <;> by_cases hj1 : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj1] at hvi; rw [Nat.mod_eq_of_lt hi1] at hvj; omega
        · rw [show j.val + 1 = m by omega, Nat.mod_self] at hvi
          rw [Nat.mod_eq_of_lt hi1] at hvj; omega
        · rw [Nat.mod_eq_of_lt hj1] at hvi
          rw [show i.val + 1 = m by omega, Nat.mod_self] at hvj; omega
        · rw [show j.val + 1 = m by omega, Nat.mod_self] at hvi
          rw [show i.val + 1 = m by omega, Nat.mod_self] at hvj; omega
      · exfalso
        have h_eq := hinj h2
        rw [hi_eq] at h_eq
        have hv := congrArg Fin.val h_eq
        simp only [cycNext_val] at hv
        have hj_lt : j.val < m := j.isLt
        by_cases hj1 : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj1] at hv
          by_cases hj2 : j.val + 2 < m
          · rw [Nat.mod_eq_of_lt hj2] at hv; omega
          · rw [show j.val + 1 + 1 = m by omega, Nat.mod_self] at hv; omega
        · rw [show j.val + 1 = m by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < m)] at hv; omega
  rw [valency_def, himg, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- A closed surface triangulation is $3$-divisible in dimension $2$ iff every vertex link has
length divisible by $3$. -/
theorem isDivisibleInDim_three_two_iff
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    IsDivisibleInDim K 3 2 ↔ ∀ v : ι, 3 ∣ (K.vertexLink v).vertices.ncard := by
  simp only [isDivisibleInDim_iff, valency_two_eq_ncard_vertexLink hK]

end ValencyAndDivisibility

/-! ### 3. Combinatorial Orientations, Oriented Link Cycles, and Interior Angles -/

section OrientedLinksAndAngles

variable {ι : Type*}

/-- A boolean orientation function `o : ι → ι → ι → Bool` is a **combinatorial orientation** of `K`
if it alternates under transpositions on every $2$-simplex of `K` and assigns opposite signs to
adjacent $2$-simplices across every shared edge. -/
def IsCombOrientation (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) : Prop :=
  (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
    o b a c = !o a b c ∧ o a c b = !o a b c) ∧
  (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
    (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
    o a b c ≠ o a b d)

theorem isCombOrientation_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) :
    IsCombOrientation K o ↔
      (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
        o b a c = !o a b c ∧ o a c b = !o a b c) ∧
      (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
        (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
        o a b c ≠ o a b d) := by rfl

@[simp, grind =]
theorem isCombOrientation_iff {K : AbstractSimplicialComplex ι} {o : ι → ι → ι → Bool} :
    IsCombOrientation K o ↔
      (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
        o b a c = !o a b c ∧ o a c b = !o a b c) ∧
      (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
        (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
        o a b c ≠ o a b d) := by rfl

theorem isCombinatoriallyOrientable_iff_exists_isCombOrientation
    (K : AbstractSimplicialComplex ι) :
    K.IsCombinatoriallyOrientable ↔ ∃ o, IsCombOrientation K o :=
  isCombinatoriallyOrientable_iff

theorem IsCombOrientation.cyclic_shift {K : AbstractSimplicialComplex ι} {o : ι → ι → ι → Bool}
    (ho : IsCombOrientation K o) {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hmem : ∃ σ ∈ K, (σ : Set ι) = {a, b, c}) :
    o b c a = o a b c := by
  have h1 := (ho.1 a b c hab hbc hac hmem).1
  have hmem_bac : ∃ σ ∈ K, (σ : Set ι) = {b, a, c} := by
    obtain ⟨σ, hσ, hset⟩ := hmem
    exact ⟨σ, hσ, hset.trans (by ext x; simp; tauto)⟩
  have h2 := (ho.1 b a c hab.symm hac hbc hmem_bac).2
  rw [h2, h1, Bool.not_not]

/-- A cyclic enumeration `c : Fin m → ι` of `K.vertexLink v` is **positively oriented** with
respect to `o` if every consecutive link step `(c i, c (cycNext i))` satisfies
`o v (c i) (c (cycNext i)) = true`. -/
def IsOrientedLinkEnum (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) (v : ι)
    {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι) : Prop :=
  Function.Injective c ∧
    (K.vertexLink v).vertices = Set.range c ∧
    (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) ∧
    ∀ i : Fin m, o v (c i) (c (cycNext (by omega) i)) = true

theorem isOrientedLinkEnum_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) (v : ι)
    {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι) :
    IsOrientedLinkEnum K o v hm c ↔
      Function.Injective c ∧
        (K.vertexLink v).vertices = Set.range c ∧
        (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) ∧
        ∀ i : Fin m, o v (c i) (c (cycNext (by omega) i)) = true := by rfl

@[simp, grind =]
theorem isOrientedLinkEnum_iff {K : AbstractSimplicialComplex ι} {o : ι → ι → ι → Bool} {v : ι}
    {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι} :
    IsOrientedLinkEnum K o v hm c ↔
      Function.Injective c ∧
        (K.vertexLink v).vertices = Set.range c ∧
        (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) ∧
        ∀ i : Fin m, o v (c i) (c (cycNext (by omega) i)) = true := by rfl

private lemma cycNext_ne_cycPrev_local {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext (by omega : 0 < m) i ≠ cycPrev (by omega : 0 < m) i := by
  intro he
  have hv := congrArg Fin.val he
  simp only [cycNext_val, cycPrev_val] at hv
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
  · by_cases h1 : i.val + 1 = m
    · rw [h1, Nat.mod_self] at hv
      have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv
      have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega

private def revFin {m : ℕ} (i : Fin m) : Fin m := ⟨m - 1 - i.val, by omega⟩

private lemma revFin_revFin {m : ℕ} (i : Fin m) : revFin (revFin i) = i :=
  Fin.ext (by simp only [revFin]; omega)

private lemma revFin_cycNext {m : ℕ} (hm : 0 < m) (i : Fin m) :
    revFin (cycNext hm i) = cycPrev hm (revFin i) := by
  apply Fin.ext
  simp only [revFin, cycNext_val, cycPrev_val]
  have hi := i.isLt
  by_cases h1 : i.val + 1 = m
  · rw [h1, Nat.mod_self, Nat.sub_zero,
      show m - 1 - i.val + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m),
      show m - 1 - i.val + m - 1 = (m - 1 - (i.val + 1)) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma revFin_cycPrev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    revFin (cycPrev hm i) = cycNext hm (revFin i) := by
  rw [← revFin_revFin (cycNext hm (revFin i)), revFin_cycNext, revFin_revFin]

private def shiftFin {m : ℕ} (hm : 0 < m) (k i : Fin m) : Fin m :=
  ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩

private lemma shiftFin_cycNext {m : ℕ} (hm : 0 < m) (k i : Fin m) :
    shiftFin hm k (cycNext hm i) = cycNext hm (shiftFin hm k i) := by
  apply Fin.ext
  simp only [shiftFin, cycNext_val]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

private lemma shiftFin_cycPrev {m : ℕ} (hm : 0 < m) (k i : Fin m) :
    shiftFin hm k (cycPrev hm i) = cycPrev hm (shiftFin hm k i) := by
  rw [← cycPrev_cycNext hm (shiftFin hm k (cycPrev hm i)), ← shiftFin_cycNext, cycNext_cycPrev]

private lemma exists_isOrientedLinkEnum_of_enum {K : AbstractSimplicialComplex ι}
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v : ι) {m : ℕ} (hm : 3 ≤ m)
    (c₀ : Fin m → ι) (hinj : Function.Injective c₀)
    (hverts : (K.vertexLink v).vertices = Set.range c₀)
    (hadj : ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c₀ i) (c₀ j) ↔ cycAdj m i j) :
    ∃ c : Fin m → ι, IsOrientedLinkEnum K o v hm c := by
  classical
  have hm0 : 0 < m := by omega
  have hstep_propag : ∀ (c : Fin m → ι), Function.Injective c →
      (∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) →
      o v (c ⟨0, hm0⟩) (c (cycNext hm0 ⟨0, hm0⟩)) = true →
      ∀ i : Fin m, o v (c i) (c (cycNext hm0 i)) = true := by
    intro c hcinj hcadj h0
    have hsucc : ∀ k (hk : k < m), o v (c ⟨k, hk⟩) (c (cycNext hm0 ⟨k, hk⟩)) = true := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        let i : Fin m := ⟨k, by omega⟩
        let j : Fin m := cycNext hm0 i
        have hj_eq : j = ⟨k + 1, hk⟩ := Fin.ext (by simp [j, i, Nat.mod_eq_of_lt hk])
        rw [← hj_eq]
        have h_ih : o v (c i) (c j) = true := ih (by omega)
        have hadj_ij : (K.vertexLink v).oneSkeleton.Adj (c i) (c j) :=
          (hcadj i j).mpr ((cycAdj_iff_eq_next_or_prev hm0 i j).mpr (Or.inl rfl))
        have hadj_jk : (K.vertexLink v).oneSkeleton.Adj (c j) (c (cycNext hm0 j)) :=
          (hcadj j (cycNext hm0 j)).mpr ((cycAdj_iff_eq_next_or_prev hm0 j _).mpr (Or.inl rfl))
        obtain ⟨hij_ne, hvi, hvj, hmem1⟩ := oneSkeleton_vertexLink_adj_iff.mp hadj_ij
        obtain ⟨hjk_ne, _, hvk, hmem2⟩ := oneSkeleton_vertexLink_adj_iff.mp hadj_jk
        have hik_ne : c i ≠ c (cycNext hm0 j) := by
          intro he
          have : i = cycPrev hm0 j := (cycPrev_cycNext hm0 i).symm
          exact cycNext_ne_cycPrev_local hm j ((hcinj he).symm.trans this)
        have hmem1' : ∃ σ ∈ K, (σ : Set ι) = {v, c j, c i} :=
          ⟨{v, c i, c j}, hmem1, by ext x; simp; tauto⟩
        have hmem2' : ∃ σ ∈ K, (σ : Set ι) = {v, c j, c (cycNext hm0 j)} :=
          ⟨{v, c j, c (cycNext hm0 j)}, hmem2, by simp⟩
        have hopp := ho.2 v (c j) (c i) (c (cycNext hm0 j))
          hvj hvi hij_ne.symm hvk hjk_ne hik_ne hmem1' hmem2'
        have hflip : o v (c j) (c i) = !o v (c i) (c j) :=
          (ho.1 v (c i) (c j) hvi hij_ne hvj ⟨{v, c i, c j}, hmem1, by simp⟩).2
        rw [hflip, h_ih, Bool.not_true] at hopp
        cases hres : o v (c j) (c (cycNext hm0 j)) <;> simp_all
    exact fun i ↦ hsucc i.val i.isLt
  by_cases h0 : o v (c₀ ⟨0, hm0⟩) (c₀ (cycNext hm0 ⟨0, hm0⟩)) = true
  · exact ⟨c₀, hinj, hverts, hadj, hstep_propag c₀ hinj hadj h0⟩
  · have hrev_inj : Function.Injective (revFin (m := m)) := fun i j h ↦ by
      rw [← revFin_revFin i, ← revFin_revFin j, h]
    let c : Fin m → ι := fun i ↦ c₀ (revFin i)
    have hcinj : Function.Injective c := hinj.comp hrev_inj
    have hcverts : (K.vertexLink v).vertices = Set.range c := by
      rw [hverts]; ext x
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨revFin a, by simp [c, revFin_revFin, ha]⟩,
        fun ⟨i, hi⟩ ↦ ⟨revFin i, hi⟩⟩
    have hcadj : ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j := by
      intro i j
      rw [hadj, cycAdj_iff_eq_next_or_prev hm0, cycAdj_iff_eq_next_or_prev hm0]
      constructor
      · rintro (h | h)
        · rw [← revFin_cycPrev hm0 i] at h
          exact Or.inr (hrev_inj h)
        · rw [← revFin_cycNext hm0 i] at h
          exact Or.inl (hrev_inj h)
      · rintro (rfl | rfl)
        · exact Or.inr (revFin_cycNext hm0 i)
        · exact Or.inl (revFin_cycPrev hm0 i)
    have hadj0 : (K.vertexLink v).oneSkeleton.Adj (c ⟨0, hm0⟩) (c (cycNext hm0 ⟨0, hm0⟩)) :=
      (hcadj ⟨0, hm0⟩ _).mpr ((cycAdj_iff_eq_next_or_prev hm0 _ _).mpr (Or.inl rfl))
    obtain ⟨hne01, hv0, hv1, hmem01⟩ := oneSkeleton_vertexLink_adj_iff.mp hadj0
    have hflip0 : o v (c ⟨0, hm0⟩) (c (cycNext hm0 ⟨0, hm0⟩)) =
        !o v (c (cycNext hm0 ⟨0, hm0⟩)) (c ⟨0, hm0⟩) :=
      (ho.1 v (c (cycNext hm0 ⟨0, hm0⟩)) (c ⟨0, hm0⟩) hv1 hne01.symm hv0
        ⟨{v, c ⟨0, hm0⟩, c (cycNext hm0 ⟨0, hm0⟩)}, hmem01, by ext x; simp; tauto⟩).2
    let p := revFin (cycNext hm0 ⟨0, hm0⟩)
    have hp_next : cycNext hm0 p = revFin ⟨0, hm0⟩ := by
      dsimp only [p]; rw [← revFin_cycPrev, cycPrev_cycNext]
    have hfalse : o v (c₀ p) (c₀ (cycNext hm0 p)) = false := by
      cases hval : o v (c₀ p) (c₀ (cycNext hm0 p))
      · rfl
      · exfalso; apply h0
        let c' : Fin m → ι := fun i ↦ c₀ (shiftFin hm0 p i)
        have hshift_inj : Function.Injective (shiftFin hm0 p) := fun a b h ↦ by
          have hv := congrArg Fin.val h; simp only [shiftFin] at hv
          apply Fin.ext
          have ha := a.isLt; have hb := b.isLt; have hp := p.isLt
          by_cases h1 : a.val + p.val < m <;> by_cases h2 : b.val + p.val < m
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · rw [Nat.mod_eq_of_lt h1,
              show b.val + p.val = (b.val + p.val - m) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [show a.val + p.val = (a.val + p.val - m) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
          · rw [show a.val + p.val = (a.val + p.val - m) + m by omega,
              show b.val + p.val = (b.val + p.val - m) + m by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hc'adj : ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c' i) (c' j) ↔ cycAdj m i j := by
          intro i j
          rw [hadj, cycAdj_iff_eq_next_or_prev hm0, cycAdj_iff_eq_next_or_prev hm0]
          rw [← shiftFin_cycNext, ← shiftFin_cycPrev]
          exact or_congr (hshift_inj.eq_iff) (hshift_inj.eq_iff)
        have hsh0 : shiftFin hm0 p ⟨0, hm0⟩ = p :=
          Fin.ext (by dsimp only [shiftFin]; rw [zero_add, Nat.mod_eq_of_lt p.isLt])
        have hc'0 : o v (c' ⟨0, hm0⟩) (c' (cycNext hm0 ⟨0, hm0⟩)) = true := by
          change o v (c₀ (shiftFin hm0 p ⟨0, hm0⟩)) (c₀ (shiftFin hm0 p (cycNext hm0 ⟨0, hm0⟩))) =
            true
          rw [shiftFin_cycNext, hsh0]; exact hval
        have h1 := hstep_propag c' (hinj.comp hshift_inj) hc'adj hc'0
        let i₀ : Fin m := ⟨(m - p.val) % m, Nat.mod_lt _ hm0⟩
        have hi₀ : shiftFin hm0 p i₀ = ⟨0, hm0⟩ := by
          apply Fin.ext
          simp only [shiftFin, i₀]
          have hp_lt := p.isLt
          rw [Nat.mod_add_mod, show m - p.val + p.val = m by omega, Nat.mod_self]
        have h2 := h1 i₀
        change o v (c₀ (shiftFin hm0 p i₀)) (c₀ (shiftFin hm0 p (cycNext hm0 i₀))) = true at h2
        rwa [shiftFin_cycNext, hi₀] at h2
    have htrue0 : o v (c ⟨0, hm0⟩) (c (cycNext hm0 ⟨0, hm0⟩)) = true := by
      rw [hflip0]
      change !o v (c₀ p) (c₀ (revFin ⟨0, hm0⟩)) = true
      rw [← hp_next, hfalse]; rfl
    exact ⟨c, hcinj, hcverts, hcadj, hstep_propag c hcinj hcadj htrue0⟩

/-- On an oriented closed surface triangulation, every vertex admits a positively oriented cyclic
link enumeration. -/
theorem exists_isOrientedLinkEnum {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    (v : ι) :
    ∃ c : Fin (K.vertexLink v).vertices.ncard → ι,
      IsOrientedLinkEnum K o v
        (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices c := by
  have hcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex v)
  obtain ⟨c₀, hinj, hverts, hadj⟩ := hcyc.exists_cyclic_enum
  exact exists_isOrientedLinkEnum_of_enum ho v hcyc.three_le_ncard_vertices c₀ hinj hverts hadj

/-- Any two positively oriented cyclic link enumerations at the same vertex differ by a unique
cyclic rotation. -/
theorem IsOrientedLinkEnum.exists_unique_shift {K : AbstractSimplicialComplex ι}
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v : ι} {m : ℕ} {hm : 3 ≤ m}
    {c₁ c₂ : Fin m → ι} (h₁ : IsOrientedLinkEnum K o v hm c₁)
    (h₂ : IsOrientedLinkEnum K o v hm c₂) :
    ∃! k : Fin m, ∀ i : Fin m, c₂ i = c₁ ⟨(i.val + k.val) % m, Nat.mod_lt _ (by omega)⟩ := by
  classical
  have hm0 : 0 < m := by omega
  have hmem0 : c₂ ⟨0, hm0⟩ ∈ Set.range c₁ := by
    rw [← h₁.2.1, h₂.2.1]; exact Set.mem_range_self _
  obtain ⟨k, hk⟩ := hmem0
  have hall : ∀ n (hn : n < m),
      c₂ ⟨n, hn⟩ = c₁ ⟨(n + k.val) % m, Nat.mod_lt _ hm0⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      have hz : (⟨(0 + k.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = k :=
        Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
      rw [hz]; exact hk.symm
    | succ n ih =>
      intro hn
      let i : Fin m := ⟨n, by omega⟩
      let j : Fin m := ⟨(n + k.val) % m, Nat.mod_lt _ hm0⟩
      have hi_eq : c₂ i = c₁ j := ih (by omega)
      have hadj₂ : (K.vertexLink v).oneSkeleton.Adj (c₂ i) (c₂ (cycNext hm0 i)) :=
        (h₂.2.2.1 i _).mpr ((cycAdj_iff_eq_next_or_prev hm0 i _).mpr (Or.inl rfl))
      rw [hi_eq] at hadj₂
      obtain ⟨r, hr⟩ : c₂ (cycNext hm0 i) ∈ Set.range c₁ := by
        rw [← h₁.2.1]; exact mem_vertices_of_oneSkeleton_adj hadj₂
      rw [← hr] at hadj₂
      have hnext_eq : (⟨n + 1, hn⟩ : Fin m) = cycNext hm0 i :=
        Fin.ext (by simp [i, Nat.mod_eq_of_lt hn])
      have hnext_j : (⟨(n + 1 + k.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = cycNext hm0 j :=
        Fin.ext (by simp only [j, cycNext_val]; rw [Nat.mod_add_mod,
          show n + k.val + 1 = n + 1 + k.val by omega])
      rw [hnext_eq, hnext_j, ← hr]
      congr 1
      rcases (cycAdj_iff_eq_next_or_prev hm0 j r).mp ((h₁.2.2.1 j r).mp hadj₂) with rfl | rfl
      · rfl
      · exfalso
        have ho₂ := h₂.2.2.2 i
        rw [hi_eq, ← hr] at ho₂
        have ho₁ := h₁.2.2.2 (cycPrev hm0 j)
        rw [cycNext_cycPrev] at ho₁
        have hadj₁ : (K.vertexLink v).oneSkeleton.Adj (c₁ (cycPrev hm0 j)) (c₁ j) :=
          (h₁.2.2.1 _ j).mpr
            ((cycAdj_iff_eq_next_or_prev hm0 _ j).mpr (Or.inl (cycNext_cycPrev hm0 j).symm))
        obtain ⟨hne_pj, hv_p, hv_j, hmem_pj⟩ := oneSkeleton_vertexLink_adj_iff.mp hadj₁
        have hflip := (ho.1 v (c₁ (cycPrev hm0 j)) (c₁ j) hv_p hne_pj hv_j
          ⟨{v, c₁ (cycPrev hm0 j), c₁ j}, hmem_pj, by simp⟩).2
        rw [ho₁] at hflip
        rw [hflip] at ho₂
        cases ho₂
  refine ⟨k, fun i ↦ hall i.val i.isLt, fun k' hk' ↦ ?_⟩
  have h0 := hk' ⟨0, hm0⟩
  rw [← hk] at h0
  have hfin := h₁.1 h0
  apply Fin.ext
  have hv := congrArg Fin.val hfin
  dsimp only at hv
  rw [zero_add, Nat.mod_eq_of_lt k'.isLt] at hv
  exact hv.symm

/-- The orientation-direction interior angle $\theta([u, v][v, w]) \in \{0, \dots, m - 1\}$ between
two incident edges `{u, v}` and `{v, w}` at a vertex `v` in an oriented closed surface
triangulation `(K, o)`: the number of link steps around `v` from `u` to `w` in the orientation
direction. Returns `0` outside the valid hypotheses. -/
noncomputable def orientedEdgeAngle (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    (u v w : ι) : ℕ := by
  classical
  exact if h : K.IsClosedSurfaceTriangulation ∧ IsCombOrientation K o ∧
      K.oneSkeleton.Adj u v ∧ K.oneSkeleton.Adj v w then
    let m := (K.vertexLink v).vertices.ncard
    let hex := exists_isOrientedLinkEnum h.1 h.2.1 v
    let c : Fin m → ι := hex.choose
    have hc := hex.choose_spec
    have hu : ∃ i : Fin m, c i = u := by
      rw [← Set.mem_range, ← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr h.2.2.1.symm
    have hw : ∃ j : Fin m, c j = w := by
      rw [← Set.mem_range, ← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr h.2.2.2
    (hw.choose.val + m - hu.choose.val) % m
  else 0

/-- The interior angle $\theta([u, v][v, w]) \bmod 3 \in \mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def orientedEdgeAngleMod3 (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    (u v w : ι) : ZMod 3 :=
  (orientedEdgeAngle K o u v w : ZMod 3)

/-- Defining equation for `orientedEdgeAngleMod3`. -/
theorem orientedEdgeAngleMod3_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    (u v w : ι) :
    orientedEdgeAngleMod3 K o u v w = (orientedEdgeAngle K o u v w : ZMod 3) := by
  rfl

theorem orientedEdgeAngle_eq_of_isOrientedLinkEnum {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v w : ι} (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
    {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι} (hc : IsOrientedLinkEnum K o v hm c)
    {i j : Fin m} (hi : c i = u) (hj : c j = w) :
    orientedEdgeAngle K o u v w = (j.val + m - i.val) % m := by
  classical
  have hcond : K.IsClosedSurfaceTriangulation ∧ IsCombOrientation K o ∧
      K.oneSkeleton.Adj u v ∧ K.oneSkeleton.Adj v w := ⟨hK, ho, huv, hvw⟩
  simp only [orientedEdgeAngle, dite_eq_left hcond]
  let m₀ := (K.vertexLink v).vertices.ncard
  have hm₀ : 3 ≤ m₀ := (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices
  let c₀ : Fin m₀ → ι := (exists_isOrientedLinkEnum hK ho v).choose
  have hc₀ : IsOrientedLinkEnum K o v hm₀ c₀ := (exists_isOrientedLinkEnum hK ho v).choose_spec
  have hmeq : m = m₀ := by
    rw [show m₀ = (K.vertexLink v).vertices.ncard from rfl, hc.2.1,
      Set.ncard_range_of_injective hc.1, Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases hmeq with rfl
  obtain ⟨k, hk, _⟩ := hc₀.exists_unique_shift ho hc
  have hu : ∃ a : Fin m₀, c₀ a = u := by
    rw [← Set.mem_range, ← hc₀.2.1]; exact mem_vertices_vertexLink_iff.mpr huv.symm
  have hw : ∃ b : Fin m₀, c₀ b = w := by
    rw [← Set.mem_range, ← hc₀.2.1]; exact mem_vertices_vertexLink_iff.mpr hvw
  have hi₀ : hu.choose = ⟨(i.val + k.val) % m₀, Nat.mod_lt _ (by omega)⟩ :=
    hc₀.1 (hu.choose_spec.trans (hi.symm.trans (hk i)))
  have hj₀ : hw.choose = ⟨(j.val + k.val) % m₀, Nat.mod_lt _ (by omega)⟩ :=
    hc₀.1 (hw.choose_spec.trans (hj.symm.trans (hk j)))
  change (hw.choose.val + m₀ - hu.choose.val) % m₀ = (j.val + m₀ - i.val) % m₀
  rw [hi₀, hj₀]
  dsimp only
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hk_lt := k.isLt
  by_cases h1 : i.val + k.val < m₀ <;> by_cases h2 : j.val + k.val < m₀
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    congr 1; omega
  · have h2m : (j.val + k.val) % m₀ = j.val + k.val - m₀ := by
      have : j.val + k.val = (j.val + k.val - m₀) + m₀ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
    rw [Nat.mod_eq_of_lt h1, h2m]
    by_cases hij : i.val ≤ j.val
    · have ha : j.val + k.val - m₀ + m₀ - (i.val + k.val) = j.val - i.val := by omega
      have hb : j.val + m₀ - i.val = (j.val - i.val) + m₀ := by omega
      rw [ha, hb, Nat.add_mod_right]
    · congr 1; omega
  · have h1m : (i.val + k.val) % m₀ = i.val + k.val - m₀ := by
      have : i.val + k.val = (i.val + k.val - m₀) + m₀ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
    rw [h1m, Nat.mod_eq_of_lt h2]
    have hlt : j.val < i.val := by omega
    have hsub : j.val + k.val + m₀ - (i.val + k.val - m₀) = (j.val + m₀ - i.val) + m₀ := by omega
    rw [hsub, Nat.add_mod_right]
  · have h1m : (i.val + k.val) % m₀ = i.val + k.val - m₀ := by
      have : i.val + k.val = (i.val + k.val - m₀) + m₀ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
    have h2m : (j.val + k.val) % m₀ = j.val + k.val - m₀ := by
      have : j.val + k.val = (j.val + k.val - m₀) + m₀ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
    rw [h1m, h2m]
    congr 1; omega

/-- Backtracking along an edge gives angle `0`: $\theta([u, v][v, u]) = 0$. -/
theorem orientedEdgeAngle_self {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v : ι} (huv : K.oneSkeleton.Adj u v) :
    orientedEdgeAngle K o u v u = 0 := by
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  have hu : u ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr huv.symm
  obtain ⟨i, hi⟩ := hu
  rw [orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho huv huv.symm hc hi hi,
    Nat.add_sub_cancel_left, Nat.mod_self]

theorem orientedEdgeAngleMod3_self {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v : ι} (huv : K.oneSkeleton.Adj u v) :
    orientedEdgeAngleMod3 K o u v u = 0 := by
  simp [orientedEdgeAngleMod3, orientedEdgeAngle_self hK ho huv]

/-- For distinct neighbors $u \neq w$ of $v$, $\theta([u, v][v, w]) + \theta([w, v][v, u]) =
\mathrm{val}_2(v)$. -/
theorem orientedEdgeAngle_add_symm {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v w : ι} (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w) (huw : u ≠ w) :
    orientedEdgeAngle K o u v w + orientedEdgeAngle K o w v u = valency K 2 v := by
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  obtain ⟨i, hi⟩ : u ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr huv.symm
  obtain ⟨j, hj⟩ : w ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr hvw
  have hij : i ≠ j := fun h ↦ huw (hi.symm.trans (h ▸ hj))
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  rw [orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho huv hvw hc hi hj,
    orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hvw.symm huv.symm hc hj hi,
    valency_two_eq_ncard_vertexLink hK v]
  let m := (K.vertexLink v).vertices.ncard
  have hi_lt : i.val < m := i.isLt
  have hj_lt : j.val < m := j.isLt
  rcases lt_or_gt_of_ne hij_val with hlt | hgt
  · have h1 : (j.val + m - i.val) % m = j.val - i.val := by
      have : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + m - j.val) % m = i.val + m - j.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have h1 : (j.val + m - i.val) % m = j.val + m - i.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + m - j.val) % m = i.val - j.val := by
      have : i.val + m - j.val = (i.val - j.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

private lemma mod_add_sub_add_mod {m i j l : ℕ} (hi : i < m) (hj : j < m) :
    ((j + m - i) % m + (l + m - j) % m) % m = (l + m - i) % m := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
    show (j + m - i) + (l + m - j) = (l + m - i) + m by omega, Nat.add_mod_right]

/-- Triangle-angle addition at a vertex: if $u, w, x$ are neighbors of $v$, then
$\theta([u, v][v, x]) \equiv \theta([u, v][v, w]) + \theta([w, v][v, x]) \pmod{\mathrm{val}_2(v)}$,
and hence modulo $3$ when $3 \mid \mathrm{val}_2(v)$. -/
theorem orientedEdgeAngle_add_mod_valency {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v w x : ι} (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
    (hvx : K.oneSkeleton.Adj v x) :
    (orientedEdgeAngle K o u v w + orientedEdgeAngle K o w v x) % valency K 2 v =
      orientedEdgeAngle K o u v x % valency K 2 v := by
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  obtain ⟨i, hi⟩ : u ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr huv.symm
  obtain ⟨j, hj⟩ : w ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr hvw
  obtain ⟨l, hl⟩ : x ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr hvx
  rw [orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho huv hvw hc hi hj,
    orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hvw.symm hvx hc hj hl,
    orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho huv hvx hc hi hl,
    valency_two_eq_ncard_vertexLink hK v, Nat.mod_mod]
  exact mod_add_sub_add_mod i.isLt j.isLt

theorem orientedEdgeAngleMod3_add {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v w x : ι} (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
    (hvx : K.oneSkeleton.Adj v x) :
    orientedEdgeAngleMod3 K o u v w + orientedEdgeAngleMod3 K o w v x =
      orientedEdgeAngleMod3 K o u v x := by
  have hmod := orientedEdgeAngle_add_mod_valency hK ho huv hvw hvx
  obtain ⟨q, hq⟩ := hdiv v
  have hmod3 : (orientedEdgeAngle K o u v w + orientedEdgeAngle K o w v x) % 3 =
      orientedEdgeAngle K o u v x % 3 := by
    have h1 := congrArg (· % 3) hmod
    rw [hq, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h1
    exact h1
  simp only [orientedEdgeAngleMod3, ← Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr hmod3

private lemma edge_adj_of_triangle_mem [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {a b c : ι} (hab : a ≠ b) (hmem : ({a, b, c} : Finset ι) ∈ K) :
    K.oneSkeleton.Adj a b := by
  refine AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces hmem).2 ?_
    (Finset.insert_nonempty a {b})⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private lemma mod_succ_sub_mod {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) :
    ((i + 1) % m + m - i) % m = 1 := by
  by_cases h1 : i + 1 < m
  · rw [Nat.mod_eq_of_lt h1, show i + 1 + m - i = 1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < m)]
  · rw [show i + 1 = m by omega, Nat.mod_self, zero_add,
      show m - i = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < m)]

private lemma mod_pred_sub_mod {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) :
    ((i + m - 1) % m + m - i) % m = m - 1 := by
  by_cases h0 : i = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  · have h1 : i + m - 1 = (i - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < m),
      show i - 1 + m - i = m - 1 by omega, Nat.mod_eq_of_lt (by omega : m - 1 < m)]

/-- For a $2$-simplex `{u, v, w}` of `K`, the corner angle $\theta([u, v][v, w])$ equals `1` if
`o v u w = true` and `valency K 2 v - 1` if `o v u w = false`. -/
theorem orientedEdgeAngle_corner [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u v w : ι} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hmem : ({u, v, w} : Finset ι) ∈ K) :
    orientedEdgeAngle K o u v w = if o v u w then 1 else valency K 2 v - 1 := by
  have hadj_uv : K.oneSkeleton.Adj u v := edge_adj_of_triangle_mem huv hmem
  have hadj_vw : K.oneSkeleton.Adj v w :=
    edge_adj_of_triangle_mem hvw
      (by have : ({v, w, u} : Finset ι) = {u, v, w} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [this])
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  have hm : 3 ≤ (K.vertexLink v).vertices.ncard :=
    (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices
  have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
  obtain ⟨i, hi⟩ : u ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr hadj_uv.symm
  obtain ⟨j, hj⟩ : w ∈ Set.range c := by
    rw [← hc.2.1]; exact mem_vertices_vertexLink_iff.mpr hadj_vw
  have hlk_adj : (K.vertexLink v).oneSkeleton.Adj (c i) (c j) := by
    rw [hi, hj]
    refine oneSkeleton_vertexLink_adj_iff.mpr ⟨huw, huv.symm, hvw, ?_⟩
    have : ({v, u, w} : Finset ι) = {u, v, w} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [this]
  rw [orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hadj_uv hadj_vw hc hi hj,
    valency_two_eq_ncard_vertexLink hK v]
  rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp ((hc.2.2.1 i j).mp hlk_adj) with rfl | rfl
  · have ho_true : o v u w = true := by rw [← hi, ← hj]; exact hc.2.2.2 i
    rw [ho_true, ite_eq_left rfl]
    simp only [cycNext_val]
    exact mod_succ_sub_mod hm i.isLt
  · have ho_prev := hc.2.2.2 (cycPrev hm0 i)
    rw [cycNext_cycPrev] at ho_prev
    have hflip := (ho.1 v (c (cycPrev hm0 i)) (c i)
      (by rw [hj]; exact hvw) (by rw [hj, hi]; exact huw.symm) (by rw [hi]; exact huv.symm)
      ⟨({u, v, w} : Finset ι), hmem, by
        rw [hi, hj]
        ext x
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto⟩).2
    rw [ho_prev] at hflip
    have ho_false : o v u w = false := by rw [← hi, ← hj]; exact hflip
    rw [ho_false]
    simp only [Bool.false_eq_true, ↓reduceIte, cycPrev_val]
    exact mod_pred_sub_mod hm i.isLt

/-- **Triangle rerouting identity modulo 3** (`main.tex`,
lines 118--125): replacing an edge `[u, v]` by `[u, w][w, v]` across a $2$-simplex `{u, v, w}`
preserves the total angle modulo $3$ when `K` is $3$-divisible in dimension $2$. -/
theorem orientedEdgeAngleMod3_triangle_reroute [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {a u v w b : ι} (hau : K.oneSkeleton.Adj a u) (hvb : K.oneSkeleton.Adj v b)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hmem : ({u, v, w} : Finset ι) ∈ K) :
    orientedEdgeAngleMod3 K o a u w +
      orientedEdgeAngleMod3 K o u w v +
      orientedEdgeAngleMod3 K o w v b =
    orientedEdgeAngleMod3 K o a u v +
      orientedEdgeAngleMod3 K o u v b := by
  have hadj_uv : K.oneSkeleton.Adj u v := edge_adj_of_triangle_mem huv hmem
  have hadj_uw : K.oneSkeleton.Adj u w :=
    edge_adj_of_triangle_mem huw
      (by have : ({u, w, v} : Finset ι) = {u, v, w} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [this])
  have hadj_vw : K.oneSkeleton.Adj v w :=
    edge_adj_of_triangle_mem hvw
      (by have : ({v, w, u} : Finset ι) = {u, v, w} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [this])
  rw [← orientedEdgeAngleMod3_add hK hdiv ho hau hadj_uv hadj_uw,
    ← orientedEdgeAngleMod3_add hK hdiv ho hadj_vw.symm hadj_uv.symm hvb]
  have h1 : orientedEdgeAngleMod3 K o v u w =
      ((if o u v w then 1 else valency K 2 u - 1 : ℕ) : ZMod 3) := by
    simp only [orientedEdgeAngleMod3]
    rw [orientedEdgeAngle_corner hK ho huv.symm huw hvw
      (by have : ({v, u, w} : Finset ι) = {u, v, w} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [this])]
  have h2 : orientedEdgeAngleMod3 K o u w v =
      ((if o w u v then 1 else valency K 2 w - 1 : ℕ) : ZMod 3) := by
    simp only [orientedEdgeAngleMod3]
    rw [orientedEdgeAngle_corner hK ho huw hvw.symm huv
      (by have : ({u, w, v} : Finset ι) = {u, v, w} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [this])]
  have h3 : orientedEdgeAngleMod3 K o w v u =
      ((if o v w u then 1 else valency K 2 v - 1 : ℕ) : ZMod 3) := by
    simp only [orientedEdgeAngleMod3]
    rw [orientedEdgeAngle_corner hK ho hvw.symm huv.symm huw.symm
      (by have : ({w, v, u} : Finset ι) = {u, v, w} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [this])]
  have hcyc2 : o v w u = o u v w :=
    ho.cyclic_shift huv hvw huw ⟨({u, v, w} : Finset ι), hmem, by simp⟩
  have hcyc1 : o w u v = o u v w :=
    (ho.cyclic_shift hvw huw.symm huv.symm ⟨({v, w, u} : Finset ι),
      by have : ({v, w, u} : Finset ι) = {u, v, w} := by
           ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
         rwa [this],
      by ext x
         simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
           Set.mem_singleton_iff]⟩).trans hcyc2
  rw [h1, h2, h3, hcyc1, hcyc2]
  obtain ⟨qu, hqu⟩ := hdiv u
  obtain ⟨qw, hqw⟩ := hdiv w
  obtain ⟨qv, hqv⟩ := hdiv v
  have hqu1 : 1 ≤ 3 * qu := by
    have := (isInteriorVertex_iff.mp (hK.isInteriorVertex u)).three_le_ncard_vertices
    rw [← valency_two_eq_ncard_vertexLink hK u, hqu] at this; omega
  have hqw1 : 1 ≤ 3 * qw := by
    have := (isInteriorVertex_iff.mp (hK.isInteriorVertex w)).three_le_ncard_vertices
    rw [← valency_two_eq_ncard_vertexLink hK w, hqw] at this; omega
  have hqv1 : 1 ≤ 3 * qv := by
    have := (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices
    rw [← valency_two_eq_ncard_vertexLink hK v, hqv] at this; omega
  have h30 : (3 : ZMod 3) = 0 := by decide
  cases o u v w
  · simp only [Bool.false_eq_true, ↓reduceIte, hqu, hqw, hqv]
    have hcu : ((3 * qu - 1 : ℕ) : ZMod 3) = -1 := by
      rw [Nat.cast_sub hqu1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h30, zero_mul, zero_sub]
    have hcw : ((3 * qw - 1 : ℕ) : ZMod 3) = -1 := by
      rw [Nat.cast_sub hqw1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h30, zero_mul, zero_sub]
    have hcv : ((3 * qv - 1 : ℕ) : ZMod 3) = -1 := by
      rw [Nat.cast_sub hqv1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h30, zero_mul, zero_sub]
    rw [hcu, hcw, hcv]
    calc orientedEdgeAngleMod3 K o a u v + (-1) + (-1) +
          ((-1) + orientedEdgeAngleMod3 K o u v b)
        = -(3 : ZMod 3) + orientedEdgeAngleMod3 K o a u v + orientedEdgeAngleMod3 K o u v b := by
            ring
      _ = orientedEdgeAngleMod3 K o a u v + orientedEdgeAngleMod3 K o u v b := by
            rw [h30, neg_zero, zero_add]
  · simp only [↓reduceIte, Nat.cast_one]
    calc orientedEdgeAngleMod3 K o a u v + 1 + 1 + (1 + orientedEdgeAngleMod3 K o u v b)
        = (3 : ZMod 3) + orientedEdgeAngleMod3 K o a u v + orientedEdgeAngleMod3 K o u v b := by
            ring
      _ = orientedEdgeAngleMod3 K o a u v + orientedEdgeAngleMod3 K o u v b := by
            rw [h30, zero_add]

end OrientedLinksAndAngles

end Papers.arxiv_2609_02701
