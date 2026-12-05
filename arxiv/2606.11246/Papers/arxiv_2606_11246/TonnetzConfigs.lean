module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Nineteen to the Dozen:
   Embedding the Neo-Riemannian Tonnetz into a Cyclic 19_3 Symmetric Configuration",
   arXiv:2606.11246 (v1), https://arxiv.org/abs/2606.11246v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Harmonic Configurations $12_3$ ($D_{222}$) and $19_3$

This module formalizes the combinatorial incidence graphs of the 12-tone equal-temperament
(12-TET) Neo-Riemannian Tonnetz ($D_{222}$) and the cyclic 19-tone equal-temperament (19-TET)
$19_3$ configuration, together with the alternating $(+14, -6)$ Hamiltonian cycle on $19_3$ and
the difference-set characterization of girth-$\ge 6$ cyclic $19_3$ configurations.

## Main declarations

- `Papers.arxiv_2606_11246.majorTriad12`, `Papers.arxiv_2606_11246.minorTriad12`,
  `Papers.arxiv_2606_11246.triad12Pitches`, `Papers.arxiv_2606_11246.tonnetz12`:
  the 24-vertex, 36-edge, 3-regular bipartite 12-TET Tonnetz graph $D_{222}$.
- `Papers.arxiv_2606_11246.majorTriad19`, `Papers.arxiv_2606_11246.minorTriad19`,
  `Papers.arxiv_2606_11246.triad19Pitches`, `Papers.arxiv_2606_11246.tonnetz19`,
  `Papers.arxiv_2606_11246.tonnetz12_vertex_card`,
  `Papers.arxiv_2606_11246.tonnetz19_vertex_card`:
  the 24-vertex $12_3$ Tonnetz ($D_{222}$) and 38-vertex, 57-edge, 3-regular bipartite 19-TET
  configuration graph $19_3$.
- `Papers.arxiv_2606_11246.hamiltonian19`: the canonical 38-cycle on `tonnetz19` alternating
  voice-leading steps of $+14$ and $-6$ modulo $19$.
- `Papers.arxiv_2606_11246.cyclicLevi19`, `Papers.arxiv_2606_11246.validDiffTriples19`,
  `Papers.arxiv_2606_11246.cyclicLevi19_girth6_iff_mem_validDiffTriples19`,
  `Papers.arxiv_2606_11246.validDiffTriples19_card`:
  difference-set characterization and enumeration ($16 + 5 = 21$) of cyclic $19_3$
  configurations.

## Source correspondence

Corresponds to `5_solutions.tex` (`arXiv:2606.11246v1`), Section 2:
- Definition 1 (`5_solutions.tex:53-60`): `majorTriad12`, `minorTriad12`, `triad12Pitches`,
  `tonnetz12`, `tonnetz12_adj_iff_common_tones`, `tonnetz12_regular`, `tonnetz12_edgeFinset_card`.
- Definition 2 (`5_solutions.tex:66-73`): `majorTriad19`, `minorTriad19`, `triad19Pitches`,
  `tonnetz19`, `tonnetz19_adj_iff_common_tones`, `tonnetz19_regular`, `tonnetz19_edgeFinset_card`.
- Observation 1 (`5_solutions.tex:78-86`): `cyclicLevi19`, `unsignedMod19`,
  `validDiffTriples19`, `cyclicLevi19_girth6_iff_mem_validDiffTriples19`,
  `validDiffTriples19_add_card`, `validDiffTriples19_sum19_card`, `validDiffTriples19_card`.
- Figure 1 (`5_solutions.tex:91-134`): `hamiltonian19`,
  `hamiltonian19_adj_succ`, `hamiltonian19_step_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11246

open SimpleGraph

private instance instNeZero19 : NeZero 19 := ⟨by decide⟩

/-! ### Section 2.1: The $12_3$ Tonnetz ($D_{222}$) -/

/-- Major triad $M^{12}_k = \{k, k+4, k+7\} \subset \mathbb{Z}_{12}$ in 12-TET. -/
def majorTriad12 (k : ZMod 12) : Finset (ZMod 12) := {k, k + 4, k + 7}

/-- Minor triad $m^{12}_k = \{k, k+3, k+7\} \subset \mathbb{Z}_{12}$ in 12-TET. -/
def minorTriad12 (k : ZMod 12) : Finset (ZMod 12) := {k, k + 3, k + 7}

/-- Pitch-class subset of a vertex of the 12-TET Tonnetz (`Sum.inl k` for Major $M^{12}_k$,
`Sum.inr k` for minor $m^{12}_k$). -/
def triad12Pitches : ZMod 12 ⊕ ZMod 12 → Finset (ZMod 12)
  | Sum.inl k => majorTriad12 k
  | Sum.inr k => minorTriad12 k

/-- Voice-leading adjacency relation on the 24 vertices of the 12-TET Tonnetz $D_{222}$:
$M^{12}_k$ connects to $m^{12}_k$ (Parallel), $m^{12}_{k+4}$, and $m^{12}_{k+9}$. -/
def tonnetz12Adj : ZMod 12 ⊕ ZMod 12 → ZMod 12 ⊕ ZMod 12 → Prop
  | Sum.inl k, Sum.inr k' => k' = k ∨ k' = k + 4 ∨ k' = k + 9
  | Sum.inr k, Sum.inl k' => k' = k ∨ k' = k + 8 ∨ k' = k + 3
  | _, _ => False

instance instDecidableRelTonnetz12Adj : DecidableRel tonnetz12Adj
  | Sum.inl _, Sum.inl _ => instDecidableFalse
  | Sum.inl k, Sum.inr k' =>
      inferInstanceAs (Decidable (k' = k ∨ k' = k + 4 ∨ k' = k + 9))
  | Sum.inr k, Sum.inl k' =>
      inferInstanceAs (Decidable (k' = k ∨ k' = k + 8 ∨ k' = k + 3))
  | Sum.inr _, Sum.inr _ => instDecidableFalse

/-- The 12-TET Neo-Riemannian Tonnetz graph $D_{222}$ on 24 vertices (`ZMod 12 ⊕ ZMod 12`). -/
def tonnetz12 : SimpleGraph (ZMod 12 ⊕ ZMod 12) where
  Adj := tonnetz12Adj
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance instDecidableRelTonnetz12 : DecidableRel tonnetz12.Adj :=
  instDecidableRelTonnetz12Adj

/-- Two vertices of `tonnetz12` are adjacent if and only if they have opposite chord quality
(Major vs. minor) and share exactly two pitch classes. -/
theorem tonnetz12_adj_iff_common_tones (u v : ZMod 12 ⊕ ZMod 12) :
    tonnetz12.Adj u v ↔
      (u.isLeft ↔ v.isRight) ∧ (triad12Pitches u ∩ triad12Pitches v).card = 2 := by
  revert u v
  decide

/-- The 12-TET Tonnetz $D_{222}$ has $24$ vertices. -/
theorem tonnetz12_vertex_card : Fintype.card (ZMod 12 ⊕ ZMod 12) = 24 := by
  decide

/-- Every vertex of `tonnetz12` has degree $3$. -/
theorem tonnetz12_regular : tonnetz12.IsRegularOfDegree 3 := by
  intro v
  revert v
  decide

/-- The 12-TET Tonnetz $D_{222}$ has $36$ edges. -/
theorem tonnetz12_edgeFinset_card : tonnetz12.edgeFinset.card = 36 := by
  decide

/-- `tonnetz12` has no cycles of length $3$ or $4$ (girth $\ge 6$). -/
theorem tonnetz12_no_short_cycles :
    ∀ a b c d : ZMod 12 ⊕ ZMod 12,
      ¬ (tonnetz12.Adj a b ∧ tonnetz12.Adj b c ∧ tonnetz12.Adj c a) ∧
      ¬ (a ≠ c ∧ b ≠ d ∧ tonnetz12.Adj a b ∧ tonnetz12.Adj b c ∧
          tonnetz12.Adj c d ∧ tonnetz12.Adj d a) := by
  intro a b c d
  constructor
  · cases a <;> cases b <;> cases c <;> simp [tonnetz12, tonnetz12Adj]
  · cases a with
    | inl r₁ =>
      cases b with
      | inl _ => simp [tonnetz12, tonnetz12Adj]
      | inr s₁ =>
        cases c with
        | inl r₂ =>
          cases d with
          | inl _ => simp [tonnetz12, tonnetz12Adj]
          | inr s₂ =>
            rintro ⟨hac, hbd, hab, hbc, hcd, hda⟩
            have h1 : s₁ = r₁ ∨ s₁ = r₁ + 4 ∨ s₁ = r₁ + 9 := hab
            have h2 : r₁ = s₂ ∨ r₁ = s₂ + 8 ∨ r₁ = s₂ + 3 := hda
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            all_goals
              simp only [h1, h2] at hac hbd hbc hcd
              clear hab hda h1 h2 r₁ s₁
              revert s₂ r₂ hac hbd hbc hcd; decide
        | inr _ => simp [tonnetz12, tonnetz12Adj]
    | inr s₁ =>
      cases b with
      | inl r₁ =>
        cases c with
        | inl _ => simp [tonnetz12, tonnetz12Adj]
        | inr s₂ =>
          cases d with
          | inl r₂ =>
            rintro ⟨hac, hbd, hab, hbc, hcd, hda⟩
            have h1 : r₁ = s₁ ∨ r₁ = s₁ + 8 ∨ r₁ = s₁ + 3 := hab
            have h2 : s₁ = r₂ ∨ s₁ = r₂ + 4 ∨ s₁ = r₂ + 9 := hda
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            all_goals
              simp only [h1, h2] at hac hbd hbc hcd
              clear hab hda h1 h2 r₁ s₁
              revert r₂ s₂ hac hbd hbc hcd; decide
          | inr _ => simp [tonnetz12, tonnetz12Adj]
      | inr _ => simp [tonnetz12, tonnetz12Adj]

/-! ### Section 2.2: The $19_3$ Microtonal Configuration -/

/-- Major triad $M^{19}_r = \{r, r+6, r+11\} \subset \mathbb{Z}_{19}$ in 19-TET. -/
def majorTriad19 (r : ZMod 19) : Finset (ZMod 19) := {r, r + 6, r + 11}

@[simp]
theorem majorTriad19_def (r : ZMod 19) : majorTriad19 r = {r, r + 6, r + 11} := rfl

/-- Minor triad $m^{19}_r = \{r, r+5, r+11\} \subset \mathbb{Z}_{19}$ in 19-TET. -/
def minorTriad19 (r : ZMod 19) : Finset (ZMod 19) := {r, r + 5, r + 11}

@[simp]
theorem minorTriad19_def (r : ZMod 19) : minorTriad19 r = {r, r + 5, r + 11} := rfl

/-- Pitch-class subset of a vertex of the 19-TET configuration (`Sum.inl r` for Major $M^{19}_r$,
`Sum.inr r` for minor $m^{19}_r$). -/
def triad19Pitches : ZMod 19 ⊕ ZMod 19 → Finset (ZMod 19)
  | Sum.inl r => majorTriad19 r
  | Sum.inr r => minorTriad19 r

@[simp]
theorem triad19Pitches_inl (r : ZMod 19) :
    triad19Pitches (Sum.inl r) = majorTriad19 r := rfl

@[simp]
theorem triad19Pitches_inr (r : ZMod 19) :
    triad19Pitches (Sum.inr r) = minorTriad19 r := rfl

/-- Voice-leading adjacency relation on the 38 vertices of the cyclic $19_3$ configuration:
$M^{19}_r$ connects to $m^{19}_r$ (Parallel), $m^{19}_{r+6}$ (Relative), and
$m^{19}_{r+14}$ (Leading-Tone). -/
def tonnetz19Adj : ZMod 19 ⊕ ZMod 19 → ZMod 19 ⊕ ZMod 19 → Prop
  | Sum.inl r, Sum.inr r' => r' = r ∨ r' = r + 6 ∨ r' = r + 14
  | Sum.inr r, Sum.inl r' => r' = r ∨ r' = r + 13 ∨ r' = r + 5
  | _, _ => False

@[simp]
theorem tonnetz19Adj_inl_inl (r r' : ZMod 19) :
    tonnetz19Adj (Sum.inl r) (Sum.inl r') ↔ False := Iff.rfl

@[simp]
theorem tonnetz19Adj_inr_inr (r r' : ZMod 19) :
    tonnetz19Adj (Sum.inr r) (Sum.inr r') ↔ False := Iff.rfl

@[simp]
theorem tonnetz19Adj_inl_inr (r r' : ZMod 19) :
    tonnetz19Adj (Sum.inl r) (Sum.inr r') ↔ r' = r ∨ r' = r + 6 ∨ r' = r + 14 := Iff.rfl

@[simp]
theorem tonnetz19Adj_inr_inl (r r' : ZMod 19) :
    tonnetz19Adj (Sum.inr r) (Sum.inl r') ↔ r' = r ∨ r' = r + 13 ∨ r' = r + 5 := Iff.rfl

instance instDecidableRelTonnetz19Adj : DecidableRel tonnetz19Adj
  | Sum.inl _, Sum.inl _ => instDecidableFalse
  | Sum.inl r, Sum.inr r' =>
      inferInstanceAs (Decidable (r' = r ∨ r' = r + 6 ∨ r' = r + 14))
  | Sum.inr r, Sum.inl r' =>
      inferInstanceAs (Decidable (r' = r ∨ r' = r + 13 ∨ r' = r + 5))
  | Sum.inr _, Sum.inr _ => instDecidableFalse

/-- The 38-vertex cyclic $19_3$ configuration graph generated by the offset $\{0, 6, 14\}$. -/
def tonnetz19 : SimpleGraph (ZMod 19 ⊕ ZMod 19) where
  Adj := tonnetz19Adj
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

theorem tonnetz19_adj (u v : ZMod 19 ⊕ ZMod 19) :
    tonnetz19.Adj u v ↔ tonnetz19Adj u v := Iff.rfl

instance instDecidableRelTonnetz19 : DecidableRel tonnetz19.Adj :=
  instDecidableRelTonnetz19Adj

/-- Two vertices of `tonnetz19` are adjacent if and only if they have opposite chord quality
and share exactly two pitch classes. -/
theorem tonnetz19_adj_iff_common_tones (u v : ZMod 19 ⊕ ZMod 19) :
    tonnetz19.Adj u v ↔
      (u.isLeft ↔ v.isRight) ∧ (triad19Pitches u ∩ triad19Pitches v).card = 2 := by
  revert u v
  decide

/-- The cyclic $19_3$ configuration graph has $38$ vertices. -/
theorem tonnetz19_vertex_card : Fintype.card (ZMod 19 ⊕ ZMod 19) = 38 := by
  decide

/-- Every vertex of `tonnetz19` has degree $3$. -/
theorem tonnetz19_regular : tonnetz19.IsRegularOfDegree 3 := by
  intro v
  revert v
  decide

/-- The cyclic $19_3$ configuration graph has $57$ edges. -/
theorem tonnetz19_edgeFinset_card : tonnetz19.edgeFinset.card = 57 := by
  decide

/-- `tonnetz19` has no cycles of length $3$ or $4$ (girth $\ge 6$). -/
theorem tonnetz19_no_short_cycles :
    ∀ a b c d : ZMod 19 ⊕ ZMod 19,
      ¬ (tonnetz19.Adj a b ∧ tonnetz19.Adj b c ∧ tonnetz19.Adj c a) ∧
      ¬ (a ≠ c ∧ b ≠ d ∧ tonnetz19.Adj a b ∧ tonnetz19.Adj b c ∧
          tonnetz19.Adj c d ∧ tonnetz19.Adj d a) := by
  intro a b c d
  constructor
  · cases a <;> cases b <;> cases c <;> simp [tonnetz19, tonnetz19Adj]
  · cases a with
    | inl r₁ =>
      cases b with
      | inl _ => simp [tonnetz19, tonnetz19Adj]
      | inr s₁ =>
        cases c with
        | inl r₂ =>
          cases d with
          | inl _ => simp [tonnetz19, tonnetz19Adj]
          | inr s₂ =>
            rintro ⟨hac, hbd, hab, hbc, hcd, hda⟩
            have h1 : s₁ = r₁ ∨ s₁ = r₁ + 6 ∨ s₁ = r₁ + 14 := hab
            have h2 : r₁ = s₂ ∨ r₁ = s₂ + 13 ∨ r₁ = s₂ + 5 := hda
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            all_goals
              simp only [h1, h2] at hac hbd hbc hcd
              clear hab hda h1 h2 r₁ s₁
              revert s₂ r₂ hac hbd hbc hcd; decide
        | inr _ => simp [tonnetz19, tonnetz19Adj]
    | inr s₁ =>
      cases b with
      | inl r₁ =>
        cases c with
        | inl _ => simp [tonnetz19, tonnetz19Adj]
        | inr s₂ =>
          cases d with
          | inl r₂ =>
            rintro ⟨hac, hbd, hab, hbc, hcd, hda⟩
            have h1 : r₁ = s₁ ∨ r₁ = s₁ + 13 ∨ r₁ = s₁ + 5 := hab
            have h2 : s₁ = r₂ ∨ s₁ = r₂ + 6 ∨ s₁ = r₂ + 14 := hda
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            all_goals
              simp only [h1, h2] at hac hbd hbc hcd
              clear hab hda h1 h2 r₁ s₁
              revert r₂ s₂ hac hbd hbc hcd; decide
          | inr _ => simp [tonnetz19, tonnetz19Adj]
      | inr _ => simp [tonnetz19, tonnetz19Adj]

/-! ### Primary Hamiltonian Cycle on $19_3$ (Figure 1) -/

/-- Canonical enumeration of the 38 vertices of `tonnetz19` along the alternating $+14$ and $-6$
voice-leading Hamiltonian cycle: even indices $2i$ give $M^{19}_{8i}$ and odd indices $2i+1$ give
$m^{19}_{8i+14}$. -/
def hamiltonian19Fun (t : ZMod 38) : ZMod 19 ⊕ ZMod 19 :=
  let i : ZMod 19 := (t.val / 2 : ℕ)
  if Even t.val then Sum.inl (8 * i) else Sum.inr (8 * i + 14)

/-- Inverse of `hamiltonian19Fun` mapping each vertex of `tonnetz19` to its position along the
38-cycle. -/
def hamiltonian19Inv : ZMod 19 ⊕ ZMod 19 → ZMod 38
  | Sum.inl r => ((2 * (12 * r).val : ℕ) : ZMod 38)
  | Sum.inr r => ((2 * (12 * (r - 14)).val + 1 : ℕ) : ZMod 38)

/-- The canonical 38-cycle equivalence `ZMod 38 ≃ ZMod 19 ⊕ ZMod 19` on `tonnetz19`. -/
def hamiltonian19 : ZMod 38 ≃ ZMod 19 ⊕ ZMod 19 where
  toFun := hamiltonian19Fun
  invFun := hamiltonian19Inv
  left_inv t := by revert t; decide
  right_inv v := by revert v; decide

/-- Every consecutive step $t \to t + 1$ along `hamiltonian19` is an edge of `tonnetz19`. -/
theorem hamiltonian19_adj_succ (t : ZMod 38) :
    tonnetz19.Adj (hamiltonian19 t) (hamiltonian19 (t + 1)) := by
  revert t
  decide

/-- The cyclic shift $t \mapsto t + 2$ along `hamiltonian19` advances both Major and
minor vertices by $+8 \pmod{19}$ (i.e. $+14 - 6 \equiv 8 \pmod{19}$). -/
theorem hamiltonian19_step_two (t : ZMod 38) :
    hamiltonian19 (t + 2) = match hamiltonian19 t with
      | Sum.inl r => Sum.inl (r + 8)
      | Sum.inr r => Sum.inr (r + 8) := by
  revert t
  decide

/-! ### Observation 1: Difference-Set Classification of Cyclic $19_3$ Configurations -/

/-- The bipartite Levi graph of the cyclic incidence structure on $\mathbb{Z}_{19}$ generated by
a base block $B \subseteq \mathbb{Z}_{19}$, where `Sum.inl r` is adjacent to `Sum.inr r'` iff
$r' - r \in B$. -/
def cyclicLevi19 (B : Finset (ZMod 19)) : SimpleGraph (ZMod 19 ⊕ ZMod 19) where
  Adj u v := match u, v with
    | Sum.inl r, Sum.inr r' => r' - r ∈ B
    | Sum.inr r', Sum.inl r => r' - r ∈ B
    | _, _ => False
  symm := ⟨fun u v => by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

@[simp]
theorem cyclicLevi19_adj_inl_inl (B : Finset (ZMod 19)) (r r' : ZMod 19) :
    (cyclicLevi19 B).Adj (Sum.inl r) (Sum.inl r') ↔ False := Iff.rfl

@[simp]
theorem cyclicLevi19_adj_inr_inr (B : Finset (ZMod 19)) (r r' : ZMod 19) :
    (cyclicLevi19 B).Adj (Sum.inr r) (Sum.inr r') ↔ False := Iff.rfl

@[simp]
theorem cyclicLevi19_adj_inl_inr (B : Finset (ZMod 19)) (r r' : ZMod 19) :
    (cyclicLevi19 B).Adj (Sum.inl r) (Sum.inr r') ↔ r' - r ∈ B := Iff.rfl

@[simp]
theorem cyclicLevi19_adj_inr_inl (B : Finset (ZMod 19)) (r' r : ZMod 19) :
    (cyclicLevi19 B).Adj (Sum.inr r') (Sum.inl r) ↔ r' - r ∈ B := Iff.rfl

instance instDecidableRelCyclicLevi19 (B : Finset (ZMod 19)) :
    DecidableRel (cyclicLevi19 B).Adj
  | Sum.inl _, Sum.inl _ => instDecidableFalse
  | Sum.inl r, Sum.inr r' => inferInstanceAs (Decidable (r' - r ∈ B))
  | Sum.inr r', Sum.inl r => inferInstanceAs (Decidable (r' - r ∈ B))
  | Sum.inr _, Sum.inr _ => instDecidableFalse

/-- `tonnetz19` is identically the cyclic Levi graph generated by the base block $\{0, 6, 14\}$. -/
theorem tonnetz19_eq_cyclicLevi19 : tonnetz19 = cyclicLevi19 {0, 6, 14} := by
  ext u v
  revert u v
  decide

/-- Unsigned representative in $\{0, \dots, 9\}$ of a residue modulo $19$, identifying $u$ and
$-u \pmod{19}$. -/
def unsignedMod19 (u : ZMod 19) : ℕ :=
  min u.val (19 - u.val)

theorem unsignedMod19_def (u : ZMod 19) :
    unsignedMod19 u = min u.val (19 - u.val) := rfl

/-- Unsigned difference triple in $\{1, \dots, 9\}$ associated to a 3-element block $B \subset
\mathbb{Z}_{19}$. -/
def blockDiffSet19 (B : Finset (ZMod 19)) : Finset ℕ :=
  (B.offDiag).image (fun p => unsignedMod19 (p.1 - p.2))

theorem blockDiffSet19_def (B : Finset (ZMod 19)) :
    blockDiffSet19 B = (B.offDiag).image (fun p => unsignedMod19 (p.1 - p.2)) := rfl

/-- The finite set of all valid 3-element unsigned difference sets $\{x, y, z\} \subseteq
\{1, \dots, 9\}$ (with $x < y < z$) satisfying either $x + y = z$ or $x + y + z = 19$. -/
def validDiffTriples19 : Finset (Finset ℕ) :=
  ((Finset.Icc 1 9).powersetCard 3).filter (fun S =>
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ (x + y = z ∨ x + y + z = 19))

private def zmod19ToFin19Add : ZMod 19 ≃+ Fin 19 where
  toFun := fun x => ⟨x.val, x.val_lt⟩
  invFun := fun i => (Nat.cast i.1 : ZMod 19)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := by ext; exact Nat.mod_eq_of_lt i.2
  map_add' x y := by ext; exact ZMod.val_add x y

private def unsignedFin19 (u : Fin 19) : ℕ := min u.1 (19 - u.1)

private def isValidDiffFin19 (x y : Fin 19) : Bool :=
  let a := unsignedFin19 x
  let b := unsignedFin19 y
  let c := unsignedFin19 (y - x)
  decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (a + b = c ∨ a + c = b ∨ b + c = a ∨ a + b + c = 19))

private def inTripleFin19 (x y u : Fin 19) : Bool :=
  decide (u = 0 ∨ u = x ∨ u = y)

private def hasNo4CycleFin19 (x y : Fin 19) : Bool :=
  (List.finRange 19).all (fun p =>
    ([0, x, y] : List (Fin 19)).all (fun a =>
      ([0, x, y] : List (Fin 19)).all (fun b =>
        !(decide (p ≠ 0 ∧ a ≠ b) &&
          inTripleFin19 x y (a - p) && inTripleFin19 x y (b - p)))))

private theorem inTripleFin19_iff_mem_list (x y u : Fin 19) :
    inTripleFin19 x y u = true ↔ u ∈ ([0, x, y] : List (Fin 19)) := by
  simp [inTripleFin19]

private theorem hasNo4CycleFin19_iff (x y : Fin 19) :
    hasNo4CycleFin19 x y = true ↔
      ¬ ∃ p a b : Fin 19, p ≠ 0 ∧ a ≠ b ∧
        inTripleFin19 x y a = true ∧ inTripleFin19 x y (a - p) = true ∧
        inTripleFin19 x y b = true ∧ inTripleFin19 x y (b - p) = true := by
  simp only [hasNo4CycleFin19, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.and_eq_false_iff, not_and, Bool.not_eq_true, not_exists]
  constructor
  · intro h p a b hp hab ha hap hb
    have hpab := h p a ((inTripleFin19_iff_mem_list x y a).mp ha)
      b ((inTripleFin19_iff_mem_list x y b).mp hb)
    simpa [hp, hab, hap] using hpab
  · intro h p a ha b hb
    by_cases hpab : p ≠ 0 ∧ a ≠ b
    · have hfalse := h p a b hpab.1 hpab.2 ((inTripleFin19_iff_mem_list x y a).mpr ha)
      by_cases hap : inTripleFin19 x y (a - p) = true <;>
        by_cases hbp : inTripleFin19 x y (b - p) = true
      · exact absurd (hfalse hap ((inTripleFin19_iff_mem_list x y b).mpr hb)) (by simp [hbp])
      · simp [hpab.1, hpab.2, hap, hbp]
      · simp [hpab.1, hpab.2, hap, hbp]
      · simp [hpab.1, hpab.2, hap, hbp]
    · simp [hpab]

private theorem girth6_fin19_bool :
    ∀ x y : Fin 19, (0 : Fin 19) ≠ x → (0 : Fin 19) ≠ y → x ≠ y →
      hasNo4CycleFin19 x y = isValidDiffFin19 x y := by
  decide

private theorem validDiffTriples19_eq :
    validDiffTriples19 =
      ({{1, 2, 3}, {1, 3, 4}, {1, 4, 5}, {1, 5, 6}, {1, 6, 7}, {1, 7, 8}, {1, 8, 9},
        {2, 3, 5}, {2, 4, 6}, {2, 5, 7}, {2, 6, 8}, {2, 7, 9}, {2, 8, 9},
        {3, 4, 7}, {3, 5, 8}, {3, 6, 9}, {3, 7, 9},
        {4, 5, 9}, {4, 6, 9}, {4, 7, 8}, {5, 6, 8}} : Finset (Finset ℕ)) := by
  decide

private theorem isValidDiffFin19_iff_mem_valid :
    ∀ x y : Fin 19, (0 : Fin 19) ≠ x → (0 : Fin 19) ≠ y → x ≠ y →
      (isValidDiffFin19 x y = true ↔
        blockDiffSet19 {0, (Nat.cast x.1 : ZMod 19), (Nat.cast y.1 : ZMod 19)} ∈
          validDiffTriples19) := by
  rw [validDiffTriples19_eq]
  decide

private theorem girth6_zero_block_iff_fin19 (x y : Fin 19)
    (h0x : (0 : Fin 19) ≠ x) (h0y : (0 : Fin 19) ≠ y) (hxy : x ≠ y) :
    (¬ ∃ p a b : Fin 19, p ≠ 0 ∧ a ≠ b ∧
      inTripleFin19 x y a = true ∧ inTripleFin19 x y (a - p) = true ∧
      inTripleFin19 x y b = true ∧ inTripleFin19 x y (b - p) = true) ↔
      blockDiffSet19 {0, (Nat.cast x.1 : ZMod 19), (Nat.cast y.1 : ZMod 19)} ∈
        validDiffTriples19 := by
  rw [← hasNo4CycleFin19_iff, girth6_fin19_bool x y h0x h0y hxy]
  exact isValidDiffFin19_iff_mem_valid x y h0x h0y hxy

/-- A 3-element base block $B \subseteq \mathbb{Z}_{19}$ generates a girth-$\ge 6$ cyclic $19_3$
configuration if and only if its unsigned difference set belongs to `validDiffTriples19`. -/
theorem cyclicLevi19_girth6_iff_mem_validDiffTriples19 (B : Finset (ZMod 19)) (hB : B.card = 3) :
    (∀ a b c d : ZMod 19 ⊕ ZMod 19,
      ¬ ((cyclicLevi19 B).Adj a b ∧ (cyclicLevi19 B).Adj b c ∧ (cyclicLevi19 B).Adj c a) ∧
      ¬ (a ≠ c ∧ b ≠ d ∧ (cyclicLevi19 B).Adj a b ∧ (cyclicLevi19 B).Adj b c ∧
          (cyclicLevi19 B).Adj c d ∧ (cyclicLevi19 B).Adj d a)) ↔
      blockDiffSet19 B ∈ validDiffTriples19 := by
  obtain ⟨b₁, b₂, b₃, h12, h13, h23, hBeq⟩ := Finset.card_eq_three.mp hB
  subst hBeq
  let e := zmod19ToFin19Add
  let x : Fin 19 := e (b₂ - b₁)
  let y : Fin 19 := e (b₃ - b₁)
  have h0x : (0 : Fin 19) ≠ x := by
    intro h0
    have h0' : (0 : ZMod 19) = b₂ - b₁ := by
      have := congrArg e.symm h0
      simpa [e, x] using this
    exact h12 (sub_eq_zero.mp h0'.symm).symm
  have h0y : (0 : Fin 19) ≠ y := by
    intro h0
    have h0' : (0 : ZMod 19) = b₃ - b₁ := by
      have := congrArg e.symm h0
      simpa [e, y] using this
    exact h13 (sub_eq_zero.mp h0'.symm).symm
  have hxy : x ≠ y := fun h => h23 (sub_left_inj.mp (e.injective h))
  have hx_val : (Nat.cast x.1 : ZMod 19) = b₂ - b₁ := e.symm_apply_apply (b₂ - b₁)
  have hy_val : (Nat.cast y.1 : ZMod 19) = b₃ - b₁ := e.symm_apply_apply (b₃ - b₁)
  have hdiff_eq : blockDiffSet19 {b₁, b₂, b₃} =
      blockDiffSet19 {0, (Nat.cast x.1 : ZMod 19), (Nat.cast y.1 : ZMod 19)} := by
    rw [hx_val, hy_val]
    ext d
    simp only [blockDiffSet19, Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
      refine ⟨⟨p - b₁, q - b₁⟩, ⟨?_, ?_, fun h => hpq (sub_left_inj.mp h)⟩, ?_⟩
      · rcases hp with rfl | rfl | rfl
        · exact Or.inl (sub_self _)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases hq with rfl | rfl | rfl
        · exact Or.inl (sub_self _)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hsub : p - b₁ - (q - b₁) = p - q := by ring
        rw [hsub]
    · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
      refine ⟨⟨u + b₁, v + b₁⟩, ⟨?_, ?_, fun h => huv (add_right_cancel h)⟩, ?_⟩
      · rcases hu with rfl | rfl | rfl
        · exact Or.inl (zero_add _)
        · exact Or.inr (Or.inl (sub_add_cancel _ _))
        · exact Or.inr (Or.inr (sub_add_cancel _ _))
      · rcases hv with rfl | rfl | rfl
        · exact Or.inl (zero_add _)
        · exact Or.inr (Or.inl (sub_add_cancel _ _))
        · exact Or.inr (Or.inr (sub_add_cancel _ _))
      · have hsub : u + b₁ - (v + b₁) = u - v := by ring
        rw [hsub]
  have hmem_fin : ∀ u : ZMod 19,
      inTripleFin19 x y (e u) = true ↔
        u + b₁ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) := by
    intro u
    simp only [inTripleFin19, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, x, y]
    have h0 : (0 : Fin 19) = e 0 := rfl
    rw [h0, e.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (by rw [h, zero_add])
      · exact Or.inr (Or.inl (by rw [h, sub_add_cancel]))
      · exact Or.inr (Or.inr (by rw [h, sub_add_cancel]))
    · rintro (h | h | h)
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl (eq_sub_of_add_eq h))
      · exact Or.inr (Or.inr (eq_sub_of_add_eq h))
  rw [hdiff_eq, ← girth6_zero_block_iff_fin19 x y h0x h0y hxy]
  constructor
  · intro hg
    rintro ⟨p, a, b, hp, hab, ha, hap, hb, hbp⟩
    let p₂ : ZMod 19 := e.symm p
    let l₁ : ZMod 19 := e.symm a + b₁
    let l₂ : ZMod 19 := e.symm b + b₁
    have hp₂ : (0 : ZMod 19) ≠ p₂ := fun h => hp (by
      have := congrArg e h.symm
      simpa [e, p₂] using this)
    have hl₁₂ : l₁ ≠ l₂ := fun h => hab (e.symm.injective (add_right_cancel h))
    have ha' : l₁ - 0 ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) := by
      rw [sub_zero, ← hmem_fin, e.apply_symm_apply]; exact ha
    have hap' : l₁ - p₂ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) := by
      have h1 : l₁ - p₂ = e.symm (a - p) + b₁ := by
        simp only [l₁, p₂, map_sub]; ring
      rw [h1, ← hmem_fin, e.apply_symm_apply]; exact hap
    have hb' : l₂ - 0 ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) := by
      rw [sub_zero, ← hmem_fin, e.apply_symm_apply]; exact hb
    have hbp' : l₂ - p₂ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) := by
      have h1 : l₂ - p₂ = e.symm (b - p) + b₁ := by
        simp only [l₂, p₂, map_sub]; ring
      rw [h1, ← hmem_fin, e.apply_symm_apply]; exact hbp
    exact (hg (Sum.inl 0) (Sum.inr l₁) (Sum.inl p₂) (Sum.inr l₂)).2
      ⟨Sum.inl_injective.ne hp₂, Sum.inr_injective.ne hl₁₂, ha', hap', hbp', hb'⟩
  · intro hno4 a b c d
    constructor
    · cases a <;> cases b <;> cases c <;> simp
    · have h4 : ∀ (p₁ p₂ l₁ l₂ : ZMod 19), p₁ ≠ p₂ → l₁ ≠ l₂ →
          l₁ - p₁ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) →
          l₁ - p₂ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) →
          l₂ - p₁ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) →
          l₂ - p₂ ∈ ({b₁, b₂, b₃} : Finset (ZMod 19)) → False := by
        intro p₁ p₂ l₁ l₂ hp hl h11 h12' h21 h22
        apply hno4
        refine ⟨e (p₂ - p₁), e (l₁ - p₁ - b₁), e (l₂ - p₁ - b₁), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0
          have h0' : p₂ - p₁ = 0 := by
            have := congrArg e.symm h0; simpa [e] using this
          exact hp (sub_eq_zero.mp h0').symm
        · intro h0
          have hsub := e.injective h0
          exact hl (sub_left_inj.mp (sub_left_inj.mp hsub))
        · rw [hmem_fin, sub_add_cancel]; exact h11
        · have hsub : e (l₁ - p₁ - b₁) - e (p₂ - p₁) = e (l₁ - p₂ - b₁) := by
            rw [← map_sub]; congr 1; ring
          rw [hsub, hmem_fin, sub_add_cancel]; exact h12'
        · rw [hmem_fin, sub_add_cancel]; exact h21
        · have hsub : e (l₂ - p₁ - b₁) - e (p₂ - p₁) = e (l₂ - p₂ - b₁) := by
            rw [← map_sub]; congr 1; ring
          rw [hsub, hmem_fin, sub_add_cancel]; exact h22
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp only [cyclicLevi19_adj_inl_inl, cyclicLevi19_adj_inr_inr, cyclicLevi19_adj_inl_inr,
          cyclicLevi19_adj_inr_inl, false_and, and_false, not_false_eq_true, ne_eq,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
      · rintro ⟨hac, hbd, h11, h12', h22, h21⟩
        exact h4 _ _ _ _ hac hbd h11 h12' h21 h22
      · rintro ⟨hac, hbd, h11, h21, h22, h12'⟩
        exact h4 _ _ _ _ hbd hac h11 h12' h21 h22

/-- Exactly $16$ valid difference sets in `validDiffTriples19` satisfy $x + y = z$. -/
theorem validDiffTriples19_add_card :
    (validDiffTriples19.filter (fun S =>
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x + y = z)).card = 16 := by
  decide

/-- Exactly $5$ valid difference sets in `validDiffTriples19` satisfy $x + y + z = 19$. -/
theorem validDiffTriples19_sum19_card :
    (validDiffTriples19.filter (fun S =>
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x + y + z = 19)).card = 5 := by
  decide

/-- There are precisely $21$ valid unsigned difference sets for cyclic $19_3$ configurations. -/
theorem validDiffTriples19_card : validDiffTriples19.card = 21 := by
  decide

end Papers.arxiv_2606_11246
