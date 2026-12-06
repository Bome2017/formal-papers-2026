module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.CylinderOdot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Irreducible Factorization of Cylinder FQHE States (`thm:fact`)

Formalization of positive monomer segmentations (`Segmentation`), the three-way monomer-block
locator (`MonomerSplit`, `Segmentation.locateMonomer`), segmented irreducible cylinder
wavefunctions `cylSegWavefn`, Theorem 1.5 (`thm:fact`, `eq:fact`), and the norm-square renewal
expansion (`eq:normPsi`) from Sections 1.3 (`FQHS_as_MPS_CMP.tex`, lines 448--485) and 4.1
(`FQHS_as_MPS_CMP.tex`, lines 1560--1585) of Severin Schraven and Simone Warzel, *"Fractional
Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v3`).

## Main declarations

- `Segmentation`, `Segmentation.append`, `Segmentation.hasBoundaryAt`, `MonomerSplit`,
  `Segmentation.locateMonomer`, `monomerSplitEquiv`: finite type of positive monomer segmentations
  `(N₁, ..., N_r)` of `N`, concatenation, boundary predicate, and unique three-way monomer-block
  decomposition.
- `cylSegWavefn`, `segNormSqProd`: iterated `⊙` product `Ψ̂_{b^{(1)}, N₁} ⊙ ⋯ ⊙ Ψ̂_{b^{(r)}, N_r}`
  (`eq:fact`) and product of squared irreducible segment norms.
- `cylWavefn_eq_sum_segWavefn`, `inner_cylSegWavefn_of_ne`, `norm_sq_cylSegWavefn`: Theorem 1.5
  (`thm:fact`) orthogonal expansion and norm-square factorization.
- `cylSegWavefn_append`, `norm_sq_cylSegWavefn_append`: multiplicativity of `cylSegWavefn` and its
  squared norm under `Segmentation.append`.
- `norm_sq_cylWavefn_eq_sum_prod`, `norm_sq_cylWavefn_eq_sum_segWavefn`: norm-square renewal
  expansion (`eq:normPsi`).

## Formalization Notes

None (the `T_{b^{(1)}, N_1}` shift typo in lines 433--434 is documented and disproved in
`Papers/arxiv_2601_12165/CylinderOdot.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Positive Segmentations of `N` and Three-Way Monomer Locator -/

section Segmentations

/-- Positive monomer segmentation `(N₁, ..., N_r)` of `N` (`N_j ≥ 1`, `∑ N_j = N`; empty list for
`N = 0`). -/
@[ext] structure Segmentation (N : ℕ) where
  /-- Ordered list of positive segment lengths. -/
  parts : List ℕ
  /-- Every segment contains at least one monomer (`1 ≤ m`). -/
  parts_pos : ∀ m ∈ parts, 1 ≤ m
  /-- Segment lengths sum to `N`. -/
  parts_sum : parts.sum = N

/-- Enumeration of positive-integer lists summing to `N`. -/
@[expose] def segLists : ℕ → List (List ℕ)
  | 0 => [[]]
  | N + 1 =>
      (List.range (N + 1)).flatMap fun k ↦
        (segLists (N - k)).map fun rest ↦ (k + 1) :: rest

/-- Characterization of membership in `segLists N`. -/
theorem mem_segLists_iff :
    ∀ {N : ℕ} {L : List ℕ}, L ∈ segLists N ↔ (∀ m ∈ L, 1 ≤ m) ∧ L.sum = N
  | 0, L => by
      simp only [segLists, List.mem_singleton]
      refine ⟨fun h ↦ by subst h; simp, fun ⟨hpos, hsum⟩ ↦ ?_⟩
      cases L with
      | nil => rfl
      | cons a as =>
          have ha := hpos a List.mem_cons_self
          simp only [List.sum_cons] at hsum; omega
  | N + 1, L => by
      simp only [segLists, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨k, _, rest, hrest, rfl⟩
        obtain ⟨hpos, hsum⟩ := mem_segLists_iff.mp hrest
        refine ⟨fun m hm ↦ ?_, by simp only [List.sum_cons, hsum]; omega⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · exact hpos m hm'
      · rintro ⟨hpos, hsum⟩
        cases L with
        | nil => simp at hsum
        | cons a as =>
            have ha := hpos a List.mem_cons_self
            simp only [List.sum_cons] at hsum
            refine ⟨a - 1, by omega, as, mem_segLists_iff.mpr ⟨fun m hm ↦
              hpos m (List.mem_cons_of_mem a hm), by omega⟩, ?_⟩
            congr 1; omega

/-- Decidable equality on `Segmentation N`. -/
instance instDecidableEqSegmentation (N : ℕ) : DecidableEq (Segmentation N) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.parts = s₂.parts) Segmentation.ext_iff.symm

/-- Finite enumeration of all segmentations of `N`. -/
instance instFintypeSegmentation (N : ℕ) : Fintype (Segmentation N) where
  elems := (segLists N).toFinset.attach.map
    ⟨fun x ↦ ⟨x.1, (mem_segLists_iff.mp (List.mem_toFinset.mp x.2)).1,
      (mem_segLists_iff.mp (List.mem_toFinset.mp x.2)).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Segmentation.parts h)⟩
  complete s := Finset.mem_map.mpr
    ⟨⟨s.parts, List.mem_toFinset.mpr (mem_segLists_iff.mpr ⟨s.parts_pos, s.parts_sum⟩)⟩,
      Finset.mem_attach _ _, by ext; rfl⟩

/-- Unique empty segmentation of `0`. -/
@[expose] def Segmentation.empty : Segmentation 0 := ⟨[], by simp, rfl⟩

@[simp] theorem Segmentation.parts_empty : Segmentation.empty.parts = [] := by rfl

/-- Every segmentation of `0` is `Segmentation.empty`. -/
theorem Segmentation.eq_empty (s : Segmentation 0) : s = Segmentation.empty := by
  refine Segmentation.ext ?_
  have h := mem_segLists_iff.mpr ⟨s.parts_pos, s.parts_sum⟩
  simp only [segLists] at h
  exact List.mem_singleton.mp h

/-- Single-block segmentation `[N]` for `1 ≤ N`. -/
@[expose] def Segmentation.single (N : ℕ) (hN : 1 ≤ N) : Segmentation N where
  parts := [N]
  parts_pos m hm := by rcases List.mem_singleton.mp hm with rfl; exact hN
  parts_sum := by simp

@[simp] theorem Segmentation.parts_single (N : ℕ) (hN : 1 ≤ N) :
    (Segmentation.single N hN).parts = [N] := by rfl

/-- Transport a segmentation along `M = N`. -/
@[expose] def Segmentation.cast {M N : ℕ} (h : M = N) (s : Segmentation M) : Segmentation N :=
  ⟨s.parts, s.parts_pos, s.parts_sum.trans h⟩

@[simp] theorem Segmentation.parts_cast {M N : ℕ} (h : M = N) (s : Segmentation M) :
    (s.cast h).parts = s.parts := by rfl

@[simp] theorem Segmentation.cast_rfl {N : ℕ} (s : Segmentation N) : s.cast rfl = s := by
  cases s; rfl

/-- Concatenation of segmentations of `N₁` and `N₂` into a segmentation of `N₁ + N₂`. -/
@[expose] def Segmentation.append {N₁ N₂ : ℕ} (s₁ : Segmentation N₁) (s₂ : Segmentation N₂) :
    Segmentation (N₁ + N₂) where
  parts := s₁.parts ++ s₂.parts
  parts_pos m hm := (List.mem_append.mp hm).elim (s₁.parts_pos m) (s₂.parts_pos m)
  parts_sum := by rw [List.sum_append, s₁.parts_sum, s₂.parts_sum]

@[simp] theorem Segmentation.parts_append {N₁ N₂ : ℕ} (s₁ : Segmentation N₁)
    (s₂ : Segmentation N₂) : (s₁.append s₂).parts = s₁.parts ++ s₂.parts := by rfl

private lemma list_eq_of_append_eq_of_pos_sum {l₁ r₁ l₂ r₂ : List ℕ}
    (hl₂ : ∀ m ∈ l₂, 1 ≤ m) (hr₁ : ∀ m ∈ l₁, 1 ≤ m)
    (hsum : l₁.sum = l₂.sum) (happ : l₁ ++ r₁ = l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact ⟨rfl, happ⟩
      | cons b bs =>
          have hb := hl₂ b List.mem_cons_self
          simp only [List.sum_nil, List.sum_cons] at hsum; omega
  | cons a as ih =>
      cases l₂ with
      | nil =>
          have ha := hr₁ a List.mem_cons_self
          simp only [List.sum_cons, List.sum_nil] at hsum; omega
      | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at happ
          obtain ⟨rfl, hrest⟩ := happ
          simp only [List.sum_cons] at hsum
          obtain ⟨h1, h2⟩ := ih (fun m hm ↦ hl₂ m (List.mem_cons_of_mem a hm))
            (fun m hm ↦ hr₁ m (List.mem_cons_of_mem a hm)) (by omega) hrest
          exact ⟨congrArg (a :: ·) h1, h2⟩

/-- Injectivity of `Segmentation.append` for fixed `(N₁, N₂)`. -/
theorem Segmentation.append_injective {N₁ N₂ : ℕ} :
    Function.Injective (fun p : Segmentation N₁ × Segmentation N₂ ↦ p.1.append p.2) := by
  rintro ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  have happ : s₁.parts ++ s₂.parts = t₁.parts ++ t₂.parts := congrArg Segmentation.parts h
  obtain ⟨h1, h2⟩ := list_eq_of_append_eq_of_pos_sum t₁.parts_pos s₁.parts_pos
    (s₁.parts_sum.trans t₁.parts_sum.symm) happ
  exact Prod.ext (Segmentation.ext h1) (Segmentation.ext h2)

/-- Number of segments in `s : Segmentation N` is at most `N`. -/
theorem Segmentation.length_le {N : ℕ} (s : Segmentation N) : s.parts.length ≤ N := by
  have hle : ∀ (L : List ℕ), (∀ m ∈ L, 1 ≤ m) → L.length ≤ L.sum := by
    intro L hpos
    induction L with
    | nil => simp
    | cons a as ih =>
        have ha := hpos a List.mem_cons_self
        have ih' := ih fun m hm ↦ hpos m (List.mem_cons_of_mem a hm)
        simp only [List.length_cons, List.sum_cons]; omega
  exact (hle s.parts s.parts_pos).trans_eq s.parts_sum

/-- Every segmentation of `N ≥ 1` has at least one segment. -/
theorem Segmentation.length_pos {N : ℕ} (hN : 1 ≤ N) (s : Segmentation N) :
    1 ≤ s.parts.length := by
  cases hp : s.parts with
  | nil => have hs := s.parts_sum; rw [hp, List.sum_nil] at hs; omega
  | cons _ _ => simp

/-- `seg : Segmentation N` has a renewal boundary at `K` (`0 ≤ K ≤ N`) if its parts split into a
prefix summing to `K` and a suffix summing to `N - K`. -/
@[expose] def Segmentation.hasBoundaryAt {N : ℕ} (seg : Segmentation N) (K : ℕ) : Prop :=
  ∃ (_ : K ≤ N) (s₁ : Segmentation K) (s₂ : Segmentation (N - K)),
    seg.parts = s₁.parts ++ s₂.parts

/-- Decidability of `Segmentation.hasBoundaryAt`. -/
instance instDecidableHasBoundaryAt {N : ℕ} (seg : Segmentation N) (K : ℕ) :
    Decidable (seg.hasBoundaryAt K) := by
  unfold Segmentation.hasBoundaryAt
  infer_instance

/-- Data of the unique active block `(M₁, M₂, M₃, s₁, s₃)` of `Segmentation N` covering monomer
`idx < N`. -/
@[ext] structure MonomerSplit (N idx : ℕ) where
  /-- Total particle count before the active block. -/
  M₁ : ℕ
  /-- Particle count of the active block (`1 ≤ M₂`). -/
  M₂ : ℕ
  /-- Total particle count after the active block. -/
  M₃ : ℕ
  /-- Partition of `N`. -/
  sum_eq : M₁ + M₂ + M₃ = N
  /-- Positivity of `M₂`. -/
  M₂_pos : 1 ≤ M₂
  /-- Active block starts at or before `idx`. -/
  le_idx : M₁ ≤ idx
  /-- Active block ends strictly after `idx`. -/
  idx_lt : idx < M₁ + M₂
  /-- Prefix segmentation on `[0, M₁)`. -/
  leftSeg : Segmentation M₁
  /-- Suffix segmentation on `[M₁ + M₂, N)`. -/
  rightSeg : Segmentation M₃

/-- Reassemble a `MonomerSplit N idx` into a `Segmentation N`. -/
@[expose] def MonomerSplit.toSeg {N idx : ℕ} (sp : MonomerSplit N idx) : Segmentation N :=
  ((sp.leftSeg.append (Segmentation.single sp.M₂ sp.M₂_pos)).append sp.rightSeg).cast sp.sum_eq

/-- Definitional unfolding of `MonomerSplit.toSeg`. -/
theorem MonomerSplit.toSeg_def {N idx : ℕ} (sp : MonomerSplit N idx) :
    sp.toSeg = ((sp.leftSeg.append (Segmentation.single sp.M₂ sp.M₂_pos)).append
      sp.rightSeg).cast sp.sum_eq := rfl

@[simp] theorem MonomerSplit.parts_toSeg {N idx : ℕ} (sp : MonomerSplit N idx) :
    sp.toSeg.parts = sp.leftSeg.parts ++ [sp.M₂] ++ sp.rightSeg.parts := by rfl

private lemma list_locate_unique :
    ∀ {l₁ r₁ l₂ r₂ : List ℕ} {m₁ m₂ idx : ℕ},
      (∀ x ∈ l₁, 1 ≤ x) → (∀ x ∈ l₂, 1 ≤ x) →
      l₁.sum ≤ idx → idx < l₁.sum + m₁ →
      l₂.sum ≤ idx → idx < l₂.sum + m₂ →
      l₁ ++ [m₁] ++ r₁ = l₂ ++ [m₂] ++ r₂ →
      l₁ = l₂ ∧ m₁ = m₂ ∧ r₁ = r₂
  | [], r₁, [], r₂, m₁, m₂, _, _, _, _, _, _, _, h => by
      simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
  | [], r₁, b :: bs, r₂, m₁, m₂, idx, _, _, _, hi1, hlo2, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp only [List.sum_nil, zero_add] at hi1
      simp only [List.sum_cons] at hlo2; omega
  | a :: as, r₁, [], r₂, m₁, m₂, idx, _, _, hlo1, _, _, hi2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp only [List.sum_nil, zero_add] at hi2
      simp only [List.sum_cons] at hlo1; omega
  | a :: as, r₁, b :: bs, r₂, m₁, m₂, idx, hl1, hl2, hlo1, hi1, hlo2, hi2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      simp only [List.sum_cons] at hlo1 hi1 hlo2 hi2
      have hlo1' : as.sum ≤ idx - a := by omega
      have hi1' : idx - a < as.sum + m₁ := by omega
      have hlo2' : bs.sum ≤ idx - a := by omega
      have hi2' : idx - a < bs.sum + m₂ := by omega
      have hrest' : as ++ [m₁] ++ r₁ = bs ++ [m₂] ++ r₂ := by
        simpa [List.append_assoc] using hrest
      obtain ⟨e1, e2, e3⟩ := list_locate_unique
        (fun x hx ↦ hl1 x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hl2 x (List.mem_cons_of_mem a hx))
        hlo1' hi1' hlo2' hi2' hrest'
      exact ⟨congrArg (a :: ·) e1, e2, e3⟩

/-- Injectivity of `MonomerSplit.toSeg`. -/
theorem MonomerSplit.toSeg_injective {N idx : ℕ} :
    Function.Injective (MonomerSplit.toSeg (N := N) (idx := idx)) := by
  intro a b h
  have hp : a.leftSeg.parts ++ [a.M₂] ++ a.rightSeg.parts =
      b.leftSeg.parts ++ [b.M₂] ++ b.rightSeg.parts := congrArg Segmentation.parts h
  obtain ⟨hl, hm, hr⟩ := list_locate_unique a.leftSeg.parts_pos b.leftSeg.parts_pos
    (a.leftSeg.parts_sum.symm ▸ a.le_idx) (a.leftSeg.parts_sum.symm ▸ a.idx_lt)
    (b.leftSeg.parts_sum.symm ▸ b.le_idx) (b.leftSeg.parts_sum.symm ▸ b.idx_lt) hp
  have hM₁ : a.M₁ = b.M₁ := a.leftSeg.parts_sum.symm.trans ((congrArg List.sum hl).trans
    b.leftSeg.parts_sum)
  have hM₃ : a.M₃ = b.M₃ := a.rightSeg.parts_sum.symm.trans ((congrArg List.sum hr).trans
    b.rightSeg.parts_sum)
  cases a; cases b
  dsimp only at hM₁ hm hM₃ hl hr
  subst hM₁; subst hm; subst hM₃
  congr
  · exact Segmentation.ext hl
  · exact Segmentation.ext hr

/-- Locate the unique active block covering monomer `idx < N` in `seg : Segmentation N`. -/
def Segmentation.locateMonomer :
    {N : ℕ} → (seg : Segmentation N) → {idx : ℕ} → idx < N →
      { sp : MonomerSplit N idx // sp.toSeg = seg }
  | _, ⟨[], _, hsum⟩, _, hidx => by simp at hsum; omega
  | _, ⟨m :: rest, hpos, hsum⟩, idx, hidx =>
      have hm : 1 ≤ m := hpos m List.mem_cons_self
      have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem m hx)
      if hlt : idx < m then
        ⟨{ M₁ := 0
           M₂ := m
           M₃ := rest.sum
           sum_eq := by simp only [List.sum_cons] at hsum; omega
           M₂_pos := hm
           le_idx := Nat.zero_le idx
           idx_lt := by omega
           leftSeg := Segmentation.empty
           rightSeg := ⟨rest, hrest_pos, rfl⟩ },
          Segmentation.ext (by simp [Segmentation.empty])⟩
      else
        let subSeg : Segmentation rest.sum := ⟨rest, hrest_pos, rfl⟩
        let ⟨sp', hsp'⟩ := Segmentation.locateMonomer subSeg
          (idx := idx - m) (by simp only [List.sum_cons] at hsum; omega)
        ⟨{ M₁ := m + sp'.M₁
           M₂ := sp'.M₂
           M₃ := sp'.M₃
           sum_eq := by
             have hs := sp'.sum_eq; simp only [List.sum_cons] at hsum; omega
           M₂_pos := sp'.M₂_pos
           le_idx := by have := sp'.le_idx; omega
           idx_lt := by have := sp'.idx_lt; omega
           leftSeg := ⟨m :: sp'.leftSeg.parts,
             fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hm) (sp'.leftSeg.parts_pos x),
             by simp [sp'.leftSeg.parts_sum]⟩
           rightSeg := sp'.rightSeg },
          Segmentation.ext (by
            have hp : sp'.leftSeg.parts ++ [sp'.M₂] ++ sp'.rightSeg.parts = rest :=
              congrArg Segmentation.parts hsp'
            simpa [List.append_assoc] using congrArg (m :: ·) hp)⟩

/-- Equivalence between `Segmentation N` and `MonomerSplit N idx` for any `idx < N`. -/
def monomerSplitEquiv {N idx : ℕ} (hidx : idx < N) :
    MonomerSplit N idx ≃ Segmentation N where
  toFun := MonomerSplit.toSeg
  invFun seg := (seg.locateMonomer hidx).1
  left_inv sp := MonomerSplit.toSeg_injective (sp.toSeg.locateMonomer hidx).2
  right_inv seg := (seg.locateMonomer hidx).2

/-- Characterization of `hasBoundaryAt idx` in terms of `MonomerSplit` (`idx < N`): a segmentation
has a renewal boundary at `idx` iff the active block covering `idx` starts at `M₁ = idx`. -/
theorem MonomerSplit.hasBoundaryAt_toSeg_iff {N idx : ℕ} (hidx : idx < N)
    (sp : MonomerSplit N idx) :
    sp.toSeg.hasBoundaryAt idx ↔ sp.M₁ = idx := by
  constructor
  · rintro ⟨_, s₁, s₂, heq⟩
    rcases hp2 : s₂.parts with _ | ⟨b, bs⟩
    · have hs2 := s₂.parts_sum; rw [hp2, List.sum_nil] at hs2; omega
    · have hb : 1 ≤ b := s₂.parts_pos b (hp2 ▸ List.mem_cons_self)
      let sp' : MonomerSplit N idx :=
        { M₁ := idx
          M₂ := b
          M₃ := bs.sum
          sum_eq := by
            have hs2 := s₂.parts_sum; rw [hp2, List.sum_cons] at hs2; omega
          M₂_pos := hb
          le_idx := le_rfl
          idx_lt := by omega
          leftSeg := s₁
          rightSeg := ⟨bs, fun x hx ↦ s₂.parts_pos x (hp2 ▸ List.mem_cons_of_mem b hx), rfl⟩ }
      have hsame : sp.toSeg = sp'.toSeg := Segmentation.ext (by
        rw [hp2] at heq
        simpa [sp', List.append_assoc] using heq)
      exact congrArg MonomerSplit.M₁ (MonomerSplit.toSeg_injective hsame)
  · intro hM₁
    refine ⟨hidx.le, sp.leftSeg.cast hM₁,
      ((Segmentation.single sp.M₂ sp.M₂_pos).append sp.rightSeg).cast (by
        have := sp.sum_eq; omega), ?_⟩
    simp [List.append_assoc]

end Segmentations

/-! ### 2. Segmented Irreducible Cylinder Wavefunctions and Theorem 1.5 (`thm:fact`) -/

section FactorizationTheorem

/-- Every canonical irreducible decomposition `IrredDecomp q b mu Ns` has positive parts summing to
`N` and satisfies `mu ⪯ rootPart q N b`. -/
theorem IrredDecomp.parts_spec {q N : ℕ} {b mu : OrdPartition N} {Ns : List ℕ}
    (h : IrredDecomp q b mu Ns) :
    ((∀ m ∈ Ns, 1 ≤ m) ∧ Ns.sum = N) ∧ mu ⪯ rootPart q N b := by
  induction h with
  | single hN _ _ hdom _ =>
      exact ⟨⟨fun m hm ↦ by rcases List.mem_singleton.mp hm with rfl; exact hN, by simp⟩, hdom⟩
  | cons hNeq hN₁ _ _ _ b₁ mu₁ b₂ mu₂ h₁ _ hb hmu _ ih =>
      refine ⟨⟨fun m hm ↦ ?_, by simp only [List.sum_cons, ih.1.2, hNeq]⟩, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact hN₁
        · exact ih.1.1 m hm'
      · subst hNeq; rw [hb, hmu]
        have hc : ∀ {M : ℕ} (p : OrdPartition M), p.cast rfl = p := fun _ ↦ by ext i; rfl
        rw [hc, hc]
        exact partConcat_domLE_rootPart q b₁ b₂ mu₁ mu₂ h₁ ih.2

/-- Canonical `Segmentation N` attached to `mu ⪯ rootPart q N b` (`1 ≤ N`). -/
def canonicalSeg (q : ℕ) {N : ℕ} (hN : 1 ≤ N) (b : OrdPartition N) {mu : OrdPartition N}
    (hmu : mu ⪯ rootPart q N b) : Segmentation N :=
  let Ns := Classical.choose (existsUnique_irredDecomp (q := q) hN (b := b) hmu)
  let hspec := (Classical.choose_spec (existsUnique_irredDecomp (q := q) hN (b := b) hmu)).1
  ⟨Ns, hspec.parts_spec.1.1, hspec.parts_spec.1.2⟩

/-- `canonicalSeg` satisfies `IrredDecomp` and is the unique segmentation doing so. -/
theorem irredDecomp_iff_eq_canonicalSeg {q N : ℕ} (hN : 1 ≤ N) {b mu : OrdPartition N}
    (hmu : mu ⪯ rootPart q N b) (seg : Segmentation N) :
    IrredDecomp q b mu seg.parts ↔ seg = canonicalSeg q hN b hmu := by
  have hspec := Classical.choose_spec (existsUnique_irredDecomp (q := q) hN (b := b) hmu)
  constructor
  · intro hd; exact Segmentation.ext (hspec.2 seg.parts hd)
  · rintro rfl; exact hspec.1

/-- Recursive list-indexed `⊙` product `Ψ̂_{b^{(1)}, N₁} ⊙ ⋯ ⊙ Ψ̂_{b^{(r)}, N_r}`. -/
@[expose] def cylSegWavefnList (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    (Ns : List ℕ) → OrdPartition Ns.sum → CylSectorSpace q γ Ns.sum
  | [], b => cylSectorCast q γ List.sum_nil.symm (cylWavefn q γ (b.cast List.sum_nil))
  | [_], b =>
      cylSectorCast q γ List.sum_singleton.symm (cylIrredWavefn q γ (b.cast List.sum_singleton))
  | M :: r :: rs, b =>
      cylSectorCast q γ List.sum_cons.symm
        (cylOdot q γ
          ((voidSegment b 0 M ((Nat.le_add_right M (r :: rs).sum).trans List.sum_cons.ge)).cast
            (Nat.sub_zero M))
          (cylIrredWavefn q γ
            ((voidSegment b 0 M ((Nat.le_add_right M (r :: rs).sum).trans List.sum_cons.ge)).cast
              (Nat.sub_zero M)))
          (cylSegWavefnList q γ (r :: rs)
            ((voidSegment b M (M + (r :: rs).sum) List.sum_cons.ge).cast
              (Nat.add_sub_cancel_left M (r :: rs).sum))))

/-- Segmented cylinder wavefunction `Ψ̂_{b^{(1)}, N₁} ⊙ ⋯ ⊙ Ψ̂_{b^{(r)}, N_r}` (`eq:fact`) for
`seg : Segmentation N`. -/
@[expose] def cylSegWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (seg : Segmentation N) : CylSectorSpace q γ N :=
  cylSectorCast q γ seg.parts_sum (cylSegWavefnList q γ seg.parts (b.cast seg.parts_sum.symm))

/-- Product `∏_{j=1}^r ‖Ψ̂_{b^{(j)}, N_j}‖²` of squared irreducible segment norms (`eq:normPsi`). -/
@[expose] def segNormSqProd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    (Ns : List ℕ) → OrdPartition Ns.sum → ℝ
  | [], _ => 1
  | M :: rs, b =>
      ‖cylIrredWavefn q γ
        ((voidSegment b 0 M ((Nat.le_add_right M rs.sum).trans List.sum_cons.ge)).cast
          (Nat.sub_zero M))‖ ^ 2 *
        segNormSqProd q γ rs
          ((voidSegment b M (M + rs.sum) List.sum_cons.ge).cast
            (Nat.add_sub_cancel_left M rs.sum))

/-- Transitivity of `cylSectorCast` along chained particle-count equalities. -/
theorem cylSectorCast_trans (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {A B C : ℕ}
    (h₁ : A = B) (h₂ : B = C) (v : CylSectorSpace q γ A) :
    cylSectorCast q γ h₂ (cylSectorCast q γ h₁ v) = cylSectorCast q γ (h₁.trans h₂) v := by
  subst h₁; subst h₂; simp

/-- Compatibility of `cylSectorCast` with `cylIrredWavefn`. -/
theorem cylIrredWavefn_cast_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {A B : ℕ}
    (h : A = B) (b : OrdPartition A) :
    cylSectorCast q γ h (cylIrredWavefn q γ b) = cylIrredWavefn q γ (b.cast h) := by
  subst h; have hb : b.cast rfl = b := by ext i; rfl
  simp [hb]

/-- Bilinear expansion of a continuous bilinear map applied to two finite sums. -/
theorem clm_sum_apply₂ {ι₁ ι₂ E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : E₁ →L[ℂ] E₂ →L[ℂ] F) (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (f : ι₁ → E₁) (g : ι₂ → E₂) :
    B (∑ i ∈ s₁, f i) (∑ j ∈ s₂, g j) = ∑ i ∈ s₁, ∑ j ∈ s₂, B (f i) (g j) := by
  induction s₁ using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, map_add, add_apply, ih, map_sum, Finset.sum_cons]

@[simp] theorem cylSegWavefnList_nil (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition ([] : List ℕ).sum) :
    cylSegWavefnList q γ [] b =
      cylSectorCast q γ List.sum_nil.symm (cylWavefn q γ (b.cast List.sum_nil)) := by rfl

@[simp] theorem cylSegWavefnList_singleton (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (M : ℕ)
    (b : OrdPartition [M].sum) :
    cylSegWavefnList q γ [M] b =
      cylSectorCast q γ List.sum_singleton.symm
        (cylIrredWavefn q γ (b.cast List.sum_singleton)) := by rfl

@[simp] theorem cylSegWavefnList_cons_cons (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    (M r : ℕ) (rs : List ℕ) (b : OrdPartition (M :: r :: rs).sum) :
    cylSegWavefnList q γ (M :: r :: rs) b =
      cylSectorCast q γ List.sum_cons.symm
        (cylOdot q γ
          ((voidSegment b 0 M ((Nat.le_add_right M (r :: rs).sum).trans List.sum_cons.ge)).cast
            (Nat.sub_zero M))
          (cylIrredWavefn q γ
            ((voidSegment b 0 M ((Nat.le_add_right M (r :: rs).sum).trans List.sum_cons.ge)).cast
              (Nat.sub_zero M)))
          (cylSegWavefnList q γ (r :: rs)
            ((voidSegment b M (M + (r :: rs).sum) List.sum_cons.ge).cast
              (Nat.add_sub_cancel_left M (r :: rs).sum)))) := by rfl

@[simp] theorem segNormSqProd_nil (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition ([] : List ℕ).sum) :
    segNormSqProd q γ [] b = 1 := by rfl

@[simp] theorem segNormSqProd_cons (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    (M : ℕ) (rs : List ℕ) (b : OrdPartition (M :: rs).sum) :
    segNormSqProd q γ (M :: rs) b =
      ‖cylIrredWavefn q γ
        ((voidSegment b 0 M ((Nat.le_add_right M rs.sum).trans List.sum_cons.ge)).cast
          (Nat.sub_zero M))‖ ^ 2 *
        segNormSqProd q γ rs
          ((voidSegment b M (M + rs.sum) List.sum_cons.ge).cast
            (Nat.add_sub_cancel_left M rs.sum)) := by rfl

/-- On the single-block segmentation `[N]` (`1 ≤ N`), `cylSegWavefn` equals `cylIrredWavefn`. -/
@[simp] theorem cylSegWavefn_single (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (hN : 1 ≤ N)
    (b : OrdPartition N) :
    cylSegWavefn q γ b (Segmentation.single N hN) = cylIrredWavefn q γ b := by
  have h : ∀ {L : List ℕ} (_ : L = [N]) (hs : L.sum = N),
      cylSectorCast q γ hs (cylSegWavefnList q γ L (b.cast hs.symm)) = cylIrredWavefn q γ b := by
    intro L hL; subst hL; intro hs
    rw [cylSegWavefnList_singleton, cylIrredWavefn_cast_eq, cylIrredWavefn_cast_eq]
    congr 1
  exact h rfl (Segmentation.single N hN).parts_sum

/-- Concatenating `voidSegment b 0 M` and `voidSegment b M (M + N₂)` recovers `b`. -/
theorem bConcat_voidSegment_eq {M N₂ : ℕ} (b : OrdPartition (M + N₂)) :
    let b₁ : OrdPartition M := (voidSegment b 0 M (Nat.le_add_right M N₂)).cast (Nat.sub_zero M)
    let b₂ : OrdPartition N₂ :=
      (voidSegment b M (M + N₂) le_rfl).cast (Nat.add_sub_cancel_left M N₂)
    bConcat b₁ b₂ = b := by
  intro b₁ b₂
  have hv := bConcat_voidSegment b (Nat.le_add_right M N₂)
  ext k
  have hk := congrArg (fun p : OrdPartition (M + N₂) ↦ p k) hv
  simp only [OrdPartition.cast_apply] at hk
  by_cases hlt : k.1 < M
  · rw [bConcat_apply_lt _ _ hlt]
    rw [bConcat_apply_lt _ _ (by simpa using hlt)] at hk
    rw [← hk]; simp [b₁]
  · have hge := not_lt.mp hlt
    rw [bConcat_apply_ge _ _ hge]
    rw [bConcat_apply_ge _ _ (by simpa using hge)] at hk
    have hl : b₁.lastVal = (voidSegment b 0 M (Nat.le_add_right M N₂)).lastVal := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · simp
      · rw [b₁.lastVal_of_pos hpos, OrdPartition.lastVal_of_pos _ (by omega)]; rfl
    rw [hl]
    simpa [b₂, show (⟨k.1 - M, by omega⟩ : Fin N₂).1 = k.1 - M from rfl] using hk

/-- Left void-segment projection of `bConcat b₁ b₂`. -/
theorem voidSegment_bConcat_left {M N₂ : ℕ} (b₁ : OrdPartition M) (b₂ : OrdPartition N₂) :
    (voidSegment (bConcat b₁ b₂) 0 M (Nat.le_add_right M N₂)).cast (Nat.sub_zero M) = b₁ := by
  refine OrdPartition.ext (funext fun i ↦ ?_)
  simp only [OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply, lt_irrefl, false_and,
    ↓reduceDIte, zero_add, tsub_zero]
  exact bConcat_apply_lt b₁ b₂ (k := ⟨i.1, by omega⟩) i.isLt

/-- Right void-segment projection of `bConcat b₁ b₂`. -/
theorem voidSegment_bConcat_right {M N₂ : ℕ} (b₁ : OrdPartition M) (b₂ : OrdPartition N₂) :
    (voidSegment (bConcat b₁ b₂) M (M + N₂) le_rfl).cast (Nat.add_sub_cancel_left M N₂) = b₂ := by
  refine OrdPartition.ext (funext fun j ↦ ?_)
  simp only [OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply]
  have hge : M ≤ M + j.1 := Nat.le_add_right M j.1
  rw [bConcat_apply_ge b₁ b₂ (k := ⟨M + j.1, by omega⟩) hge]
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · simp
  · have hm : 0 < M ∧ M ≤ M + N₂ := ⟨hpos, Nat.le_add_right M N₂⟩
    simp only [hm, and_self, ↓reduceDIte]
    rw [bConcat_apply_lt b₁ b₂ (k := ⟨M - 1, by omega⟩) (by simp; omega),
      b₁.lastVal_of_pos hpos]
    simp

private lemma irredDecomp_cons_inv {q N a : ℕ} {rest : List ℕ} (hrest : rest ≠ [])
    {b mu : OrdPartition N} (hd : IrredDecomp q b mu (a :: rest)) :
    ∃ (N₂ : ℕ) (hN : a + N₂ = N) (_ : 1 ≤ a) (_ : 1 ≤ N₂)
      (d₁ nu₁ : OrdPartition a) (d₂ nu₂ : OrdPartition N₂) (h₁ : nu₁ ⪯ rootPart q a d₁),
      isIrreducible q d₁ nu₁ ∧ b = (bConcat d₁ d₂).cast hN ∧
      mu = (partConcat q d₁ nu₁ nu₂ h₁).cast hN ∧ IrredDecomp q d₂ nu₂ rest := by
  cases hd with
  | single => exact absurd rfl hrest
  | @cons _ P₁ P₂ hP hP₁ hP₂ _ _ d₁ nu₁ d₂ nu₂ h₁ hirr hb hmu _ hr =>
      exact ⟨P₂, hP, hP₁, hP₂, d₁, nu₁, d₂, nu₂, h₁, hirr, hb, hmu, hr⟩

/-- Basis expansion of `cylSegWavefn` (`1 ≤ q`, `1 ≤ N`) over partitions `λ ⪯ λ^{(q)}_N(b)` whose
canonical irreducible segmentation equals `seg`. -/
theorem cylSegWavefn_eq_sum_irredDecomp {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) (seg : Segmentation N) :
    cylSegWavefn q γ b seg =
      ∑ lam ∈ Finset.univ.filter (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦
          seg = canonicalSeg q hN b lam.2),
        cylCoeff q γ b lam.1 • cylSectorFromOrd q γ lam.1 := by
  classical
  suffices hlist : ∀ (Ns : List ℕ) (hpos : ∀ m ∈ Ns, 1 ≤ m) (hne : Ns ≠ [])
      {S : ℕ} (hS : Ns.sum = S) (b' : OrdPartition S),
      cylSectorCast q γ hS (cylSegWavefnList q γ Ns (b'.cast hS.symm)) =
        ∑ lam ∈ Finset.univ.filter
            (fun lam : { lam : OrdPartition S // lam ⪯ rootPart q S b' } ↦
              IrredDecomp q b' lam.1 Ns),
          cylCoeff q γ b' lam.1 • cylSectorFromOrd q γ lam.1 by
    have hne : seg.parts ≠ [] := fun h0 ↦ by
      have hs := seg.parts_sum; rw [h0, List.sum_nil] at hs; omega
    rw [cylSegWavefn, hlist seg.parts seg.parts_pos hne seg.parts_sum b]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact irredDecomp_iff_eq_canonicalSeg hN lam.2 seg
  intro Ns
  induction Ns with
  | nil => intro _ hne; exact absurd rfl hne
  | cons M rs ih =>
      rcases rs with _ | ⟨r, rs'⟩
      · intro hpos _ S hS b'
        have hM : 1 ≤ M := hpos M List.mem_cons_self
        have hMS : M = S := List.sum_singleton.symm.trans hS
        subst hMS
        rw [cylSegWavefnList_singleton, cylIrredWavefn_cast_eq, cylIrredWavefn_cast_eq]
        have hb0 : (((b'.cast hS.symm).cast List.sum_singleton).cast
            List.sum_singleton.symm).cast hS = b' := by ext i; rfl
        rw [hb0, cylIrredWavefn_def]
        refine Finset.sum_bij
          (fun x _ ↦ ⟨x.1, x.2.1⟩)
          (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            IrredDecomp.single hM b' x.1 x.2.1 x.2.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext
            (congrArg (fun z : { lam : OrdPartition M // lam ⪯ rootPart q M b' } ↦ z.1) h))
          (fun y hy ↦ by
            have hd := (Finset.mem_filter.mp hy).2
            have hirr : isIrreducible q b' y.1 := by
              cases hd with
              | single _ _ _ _ hi => exact hi
              | @cons _ P₁ P₂ hP _ _ _ _ _ _ _ _ _ _ _ _ rest hr =>
                  have hs := hr.parts_spec.1.2
                  simp only [List.sum_nil] at hs; omega
            exact ⟨⟨y.1, y.2, hirr⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl
      · intro hpos _ S hS b'
        have hM : 1 ≤ M := hpos M List.mem_cons_self
        have hrs_pos : ∀ m ∈ r :: rs', 1 ≤ m :=
          fun m hm ↦ hpos m (List.mem_cons_of_mem M hm)
        set N₂ := (r :: rs').sum
        have hN₂ : 1 ≤ N₂ := by
          have hr : 1 ≤ r := hrs_pos r List.mem_cons_self
          simp only [N₂, List.sum_cons]; omega
        have hMS : M + N₂ = S := List.sum_cons.symm.trans hS
        subst hMS
        rw [cylSegWavefnList_cons_cons, cylSectorCast_trans, cylSectorCast_refl]
        let b₁ : OrdPartition M :=
          (voidSegment b' 0 M (Nat.le_add_right M N₂)).cast (Nat.sub_zero M)
        let b₂ : OrdPartition N₂ :=
          (voidSegment b' M (M + N₂) le_rfl).cast (Nat.add_sub_cancel_left M N₂)
        have hb₁_eq : (voidSegment (b'.cast hS.symm) 0 M
            ((Nat.le_add_right M N₂).trans List.sum_cons.ge)).cast (Nat.sub_zero M) = b₁ :=
          OrdPartition.ext (funext fun i ↦ by
            simp only [b₁, OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply, lt_irrefl,
              false_and, ↓reduceDIte]
            rfl)
        have hb₂_eq : (voidSegment (b'.cast hS.symm) M (M + N₂) List.sum_cons.ge).cast
            (Nat.add_sub_cancel_left M N₂) = b₂ :=
          OrdPartition.ext (funext fun j ↦ by
            simp only [b₂, OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply]
            rcases Nat.eq_zero_or_pos M with rfl | hpos_M
            · simp; rfl
            · have hm1 : 0 < M ∧ M ≤ (M :: r :: rs').sum :=
                ⟨hpos_M, (Nat.le_add_right M N₂).trans List.sum_cons.ge⟩
              have hm2 : 0 < M ∧ M ≤ M + N₂ := ⟨hpos_M, Nat.le_add_right M N₂⟩
              simp [hm1, hm2]; rfl)
        have hb_eq : bConcat b₁ b₂ = b' := bConcat_voidSegment_eq b'
        have hsub := ih hrs_pos (List.cons_ne_nil r rs') rfl b₂
        rw [cylSectorCast_refl, show b₂.cast rfl = b₂ by ext j; rfl] at hsub
        rw [hb₁_eq, hb₂_eq, ← hb_eq, cylIrredWavefn_def, hsub, clm_sum_apply₂]
        simp_rw [map_smul, smul_apply, smul_smul]
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun p _ ↦ ⟨partConcat q b₁ p.1.1 p.2.1 p.1.2.1,
            partConcat_domLE_rootPart q b₁ b₂ p.1.1 p.2.1 p.1.2.1 p.2.2⟩)
          (fun p hp ↦ by
            have hd₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              IrredDecomp.cons rfl hM hN₂ (bConcat b₁ b₂)
                (partConcat q b₁ p.1.1 p.2.1 p.1.2.1) b₁ p.1.1 b₂ p.2.1 p.1.2.1 p.1.2.2
                (by ext i; rfl) (by ext i; rfl) hd₂⟩)
          (fun p₁ _ p₂ _ heq ↦ by
            have hval := congrArg Subtype.val heq
            have h1 : p₁.1.1 = p₂.1.1 := OrdPartition.ext (funext fun i ↦ by
              have hi := congrArg (fun x : OrdPartition (M + N₂) ↦ x (Fin.castAdd N₂ i)) hval
              rw [partConcat_apply_lt q b₁ p₁.1.1 p₁.2.1 p₁.1.2.1 (by simp),
                partConcat_apply_lt q b₁ p₂.1.1 p₂.2.1 p₂.1.2.1 (by simp)] at hi
              simpa using hi)
            have h2 : p₁.2.1 = p₂.2.1 := OrdPartition.ext (funext fun j ↦ by
              have hj := congrArg (fun x : OrdPartition (M + N₂) ↦ x (Fin.natAdd M j)) hval
              have hge : M ≤ (Fin.natAdd M j).1 := by simp [Fin.natAdd]
              rw [partConcat_apply_ge q b₁ p₁.1.1 p₁.2.1 p₁.1.2.1 hge,
                partConcat_apply_ge q b₁ p₂.1.1 p₂.2.1 p₂.1.2.1 hge] at hj
              have hj' : q * M + b₁.lastVal + p₁.2.1 j = q * M + b₁.lastVal + p₂.2.1 j := by
                dsimp only [Fin.natAdd] at hj
                have hidx : (⟨M + j.1 - M, by omega⟩ : Fin N₂) = j := Fin.ext (by simp)
                rwa [hidx] at hj
              exact Nat.add_left_cancel hj')
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
          (fun y hy ↦ by
            have hd := (Finset.mem_filter.mp hy).2
            obtain ⟨P₂, hP, _, _, c₁, nu₁, c₂, nu₂, hc₁, hcirr₁, hb', hmu', hrest⟩ :=
              irredDecomp_cons_inv (List.cons_ne_nil r rs') hd
            have hlen : P₂ = N₂ := hrest.parts_spec.1.2.symm
            subst hlen
            have hc_id : ∀ {K : ℕ} (x : OrdPartition K), x.cast rfl = x :=
              fun _ ↦ by ext i; rfl
            rw [hc_id] at hb' hmu'
            have hc₁_eq : c₁ = b₁ := by
              rw [← voidSegment_bConcat_left b₁ b₂, hb', voidSegment_bConcat_left]
            have hc₂_eq : c₂ = b₂ := by
              rw [← voidSegment_bConcat_right b₁ b₂, hb', voidSegment_bConcat_right]
            subst hc₁_eq; subst hc₂_eq
            exact ⟨(⟨nu₁, hc₁, hcirr₁⟩, ⟨nu₂, hrest.parts_spec.2⟩),
              Finset.mem_product.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩⟩,
              Subtype.ext hmu'.symm⟩)
          fun p _ ↦ by
            rw [cylOdot_fromOrd hq γ b₁ p.1.1 p.2.1 p.1.2.1,
              cylCoeff_partConcat hq γ b₁ b₂ p.1.1 p.2.1 p.1.2.1 p.2.2, mul_comm]

private lemma inner_cylSectorOrbital_fromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : SectorPart q N) (mu : OrdPartition N) :
    ⟪cylSectorOrbital q γ N lam, cylSectorFromOrd q γ mu⟫_ℂ =
      if lam.1 = mu then 1 else 0 := by
  by_cases h : Odd q → StrictMono mu
  · let muS : SectorPart q N := ⟨mu, h⟩
    rw [show cylSectorFromOrd q γ mu = cylSectorOrbital q γ N muS from
      cylSectorFromOrd_of_sectorPart q γ muS,
      orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N) lam muS]
    by_cases h1 : lam = muS
    · subst h1
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0,
        ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0]
    · have h2 : ¬ lam.1 = mu := fun h0 ↦ h1 (SectorPart.ext h0)
      simp only [h1, h2, ↓reduceIte]
  · push Not at h
    have hne : lam.1 ≠ mu := fun heq ↦ h.2 (heq ▸ lam.2 h.1)
    rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ h.1 h.2, inner_zero_right,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]

private lemma inner_cylSectorFromOrd_of_ne (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    {mu₁ mu₂ : OrdPartition N} (hne : mu₁ ≠ mu₂) :
    ⟪cylSectorFromOrd q γ mu₁, cylSectorFromOrd q γ mu₂⟫_ℂ = 0 := by
  by_cases h₁ : Odd q → StrictMono mu₁
  · let muS₁ : SectorPart q N := ⟨mu₁, h₁⟩
    rw [show cylSectorFromOrd q γ mu₁ = cylSectorOrbital q γ N muS₁ from
      cylSectorFromOrd_of_sectorPart q γ muS₁,
      inner_cylSectorOrbital_fromOrd]
    have hne' : muS₁.1 ≠ mu₂ := hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne']
  · push Not at h₁
    rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ h₁.1 h₁.2, inner_zero_left]

/-- Inner product of `cylSegWavefn q γ b seg` with any occupation-basis orbital `Φ_λ`
(`1 ≤ q`, `1 ≤ N`). -/
theorem inner_cylSectorOrbital_cylSegWavefn {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) (seg : Segmentation N)
    (lam : SectorPart q N) [Decidable (lam.1 ⪯ rootPart q N b)] :
    ⟪cylSectorOrbital q γ N lam, cylSegWavefn q γ b seg⟫_ℂ =
      if hdom : lam.1 ⪯ rootPart q N b then
        if seg = canonicalSeg q hN b hdom then cylCoeff q γ b lam.1 else 0
      else 0 := by
  rw [cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg, inner_sum]
  split_ifs with hdom hseg
  · rw [Finset.sum_eq_single ⟨lam.1, hdom⟩]
    · rw [inner_smul_right, inner_cylSectorOrbital_fromOrd,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · intro mu _ hne
      have hne' : lam.1 ≠ mu.1 := fun h0 ↦ hne (Subtype.ext h0.symm)
      rw [inner_smul_right, inner_cylSectorOrbital_fromOrd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne', mul_zero]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (⟨lam.1, hdom⟩ : { mu : OrdPartition N // mu ⪯ rootPart q N b }),
          hseg⟩) hnot
  · refine Finset.sum_eq_zero fun mu hmu ↦ ?_
    have hne : lam.1 ≠ mu.1 := fun h0 ↦ by
      have hm : mu = ⟨lam.1, hdom⟩ := Subtype.ext h0.symm
      subst hm
      exact hseg (Finset.mem_filter.mp hmu).2
    rw [inner_smul_right, inner_cylSectorOrbital_fromOrd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · refine Finset.sum_eq_zero fun mu _ ↦ ?_
    have hne : lam.1 ≠ mu.1 := fun h0 ↦ hdom (h0 ▸ mu.2)
    rw [inner_smul_right, inner_cylSectorOrbital_fromOrd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-- For `1 ≤ q`, every active orbital of `cylSegWavefn q γ b seg` lies strictly below
`q * N + b.lastVal`. -/
theorem cylSegWavefn_orbital_lt {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (seg : Segmentation N) (mu : SectorPart q N)
    (hne : ⟪cylSectorOrbital q γ N mu, cylSegWavefn q γ b seg⟫_ℂ ≠ 0) :
    ∀ i : Fin N, mu.1 i < q * N + b.lastVal := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact fun i ↦ i.elim0
  · rw [inner_cylSectorOrbital_cylSegWavefn hq hN γ b seg] at hne
    by_cases hdom : mu.1 ⪯ rootPart q N b
    · exact domLE_rootPart_lt hq hdom
    · simp [hdom] at hne

/-- Theorem 1.5 (`thm:fact`, `eq:fact`): orthogonal expansion of `cylWavefn q γ b` into irreducible
segmented products `cylSegWavefn q γ b seg`. -/
theorem cylWavefn_eq_sum_segWavefn {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) :
    cylWavefn q γ b = ∑ seg : Segmentation N, cylSegWavefn q γ b seg := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : (Finset.univ : Finset (Segmentation 0)) = {Segmentation.empty} := by
      ext s; simp [s.eq_empty]
    rw [huniv, Finset.sum_singleton, cylSegWavefn]
    have h : ∀ {L : List ℕ} (_ : L = []) (hs : L.sum = 0),
        cylSectorCast q γ hs (cylSegWavefnList q γ L (b.cast hs.symm)) = cylWavefn q γ b := by
      intro L hL; subst hL; intro hs
      rw [cylSegWavefnList_nil, cylSectorCast_trans, cylSectorCast_refl]
      congr 1
    exact (h rfl Segmentation.empty.parts_sum).symm
  · refine (cylSectorBasis q γ N).repr.injective <| lp.ext <| funext fun lam ↦ ?_
    rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis, inner_cylSectorOrbital_cylWavefn,
      map_sum, lp.coeFn_sum, Finset.sum_apply]
    simp_rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis,
      inner_cylSectorOrbital_cylSegWavefn hq hN]
    by_cases hdom : lam.1 ⪯ rootPart q N b
    · simp [hdom]
    · simp [hdom, cylCoeff_eq_zero_of_not_dom q γ hdom]

/-- Theorem 1.5 (`thm:fact`): pairwise orthogonality of `cylSegWavefn q γ b seg` for distinct
segmentations `seg₁ ≠ seg₂`. -/
theorem inner_cylSegWavefn_of_ne {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {seg₁ seg₂ : Segmentation N} (hne : seg₁ ≠ seg₂) :
    ⟪cylSegWavefn q γ b seg₁, cylSegWavefn q γ b seg₂⟫_ℂ = 0 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact absurd (seg₁.eq_empty.trans seg₂.eq_empty.symm) hne
  · rw [cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg₁,
      cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg₂, sum_inner]
    refine Finset.sum_eq_zero fun mu₁ hmu₁ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun mu₂ hmu₂ ↦ ?_
    have hne_mu : mu₁.1 ≠ mu₂.1 := fun h0 ↦ by
      have hm : mu₁ = mu₂ := Subtype.ext h0
      subst hm
      exact hne ((Finset.mem_filter.mp hmu₁).2.trans (Finset.mem_filter.mp hmu₂).2.symm)
    rw [inner_smul_left, inner_smul_right, inner_cylSectorFromOrd_of_ne q γ hne_mu,
      mul_zero, mul_zero]

/-- Empty `SectorPart` in the `0`-particle sector. -/
@[expose] def emptySectorPart (q : ℕ) (b₀ : OrdPartition 0) : SectorPart q 0 :=
  ⟨b₀, fun _ ⦃i _⦄ _ ↦ i.elim0⟩

/-- In the `0`-particle sector (`1 ≤ q`), `cylWavefn` is the unique vacuum basis state. -/
theorem cylWavefn_zero_eq_orbital {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₀ : OrdPartition 0) :
    cylWavefn q γ b₀ = cylSectorOrbital q γ 0 (emptySectorPart q b₀) := by
  have hb0 : rootPart q 0 b₀ = b₀ := OrdPartition.ext (funext fun i ↦ i.elim0)
  have hdom0 : b₀ ⪯ rootPart q 0 b₀ := by rw [hb0]
  have huniv : (Finset.univ : Finset { lam : OrdPartition 0 // lam ⪯ rootPart q 0 b₀ }) =
      {⟨b₀, hdom0⟩} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (OrdPartition.ext (funext fun i ↦ i.elim0))
  rw [cylWavefn_def, huniv, Finset.sum_singleton]
  dsimp only
  have hc1 : cylCoeff q γ b₀ b₀ = 1 := by
    conv_lhs => arg 4; rw [← hb0]
    exact cylCoeff_rootPart hq γ b₀
  rw [hc1, one_smul]
  exact cylSectorFromOrd_of_sectorPart q γ (emptySectorPart q b₀)

/-- Left vacuum identity for `cylOdot` (`1 ≤ q`). -/
theorem cylOdot_zero_left {q N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₀ : OrdPartition 0) (v : CylSectorSpace q γ N₂) :
    cylOdot q γ b₀ (cylWavefn q γ b₀) v = cylSectorCast q γ (Nat.zero_add N₂).symm v := by
  let L : CylSectorSpace q γ N₂ →L[ℂ] CylSectorSpace q γ (0 + N₂) :=
    cylOdot q γ b₀ (cylWavefn q γ b₀)
  let R : CylSectorSpace q γ N₂ →L[ℂ] CylSectorSpace q γ (0 + N₂) :=
    (cylSectorCast q γ (Nat.zero_add N₂).symm).toContinuousLinearMap
  change L v = R v
  let bS : SectorPart q 0 := emptySectorPart q b₀
  have hbasis : ∀ lam : SectorPart q N₂,
      L (cylSectorOrbital q γ N₂ lam) = R (cylSectorOrbital q γ N₂ lam) := fun lam ↦ by
    dsimp only [L, R]
    have hb_last : b₀.lastVal = 0 := b₀.lastVal_zero
    rw [cylWavefn_zero_eq_orbital hq γ b₀, cylOdot_apply, hb_last, mul_zero, add_zero,
      cylOrbitalShift_zero,
      cylSymmTensorProd_orbital_of_lt q γ bS lam (fun i _ ↦ i.elim0)]
    simp only [LinearIsometry.coe_toContinuousLinearMap, cylSectorCast_orbital]
    congr 1
    exact SectorPart.ext (OrdPartition.ext (funext fun k ↦
      (concatOrd_apply_ge _ _ _ (Nat.zero_le k.1)).trans (congrArg lam.1 (Fin.ext (by simp)))))
  have hs := (cylSectorBasis q γ N₂).hasSum_repr v
  have heq : (fun lam ↦ L ((cylSectorBasis q γ N₂).repr v lam • cylSectorBasis q γ N₂ lam)) =
      fun lam ↦ R ((cylSectorBasis q γ N₂).repr v lam • cylSectorBasis q γ N₂ lam) :=
    funext fun lam ↦ by simp only [map_smul, coe_cylSectorBasis, hbasis lam]
  exact (L.hasSum hs).unique (heq ▸ R.hasSum hs)

/-- Right vacuum identity for `cylOdot` (`1 ≤ q`). -/
theorem cylOdot_zero_right {q N₁ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₀ : OrdPartition 0) (u : CylSectorSpace q γ N₁) :
    cylOdot q γ b₁ u (cylWavefn q γ b₀) = cylSectorCast q γ (Nat.add_zero N₁).symm u := by
  let L : CylSectorSpace q γ N₁ →L[ℂ] CylSectorSpace q γ (N₁ + 0) :=
    (cylOdot q γ b₁).flip (cylWavefn q γ b₀)
  let R : CylSectorSpace q γ N₁ →L[ℂ] CylSectorSpace q γ (N₁ + 0) :=
    (cylSectorCast q γ (Nat.add_zero N₁).symm).toContinuousLinearMap
  change L u = R u
  let bS : SectorPart q 0 := emptySectorPart q b₀
  have hbasis : ∀ lam : SectorPart q N₁,
      L (cylSectorOrbital q γ N₁ lam) = R (cylSectorOrbital q γ N₁ lam) := fun lam ↦ by
    dsimp only [L, R, ContinuousLinearMap.flip_apply]
    rw [cylWavefn_zero_eq_orbital hq γ b₀, cylOdot_apply, cylOrbitalShift_orbital,
      cylSymmTensorProd_orbital_of_lt q γ lam (shiftSectorPart _ bS) (fun _ j ↦ j.elim0)]
    simp only [LinearIsometry.coe_toContinuousLinearMap, cylSectorCast_orbital]
    congr 1
    exact SectorPart.ext (OrdPartition.ext (funext fun k ↦
      (concatOrd_apply_lt _ _ _ (by omega : k.1 < N₁)).trans
        (congrArg lam.1 (Fin.ext (by simp)))))
  have hs := (cylSectorBasis q γ N₁).hasSum_repr u
  have heq : (fun lam ↦ L ((cylSectorBasis q γ N₁).repr u lam • cylSectorBasis q γ N₁ lam)) =
      fun lam ↦ R ((cylSectorBasis q γ N₁).repr u lam • cylSectorBasis q γ N₁ lam) :=
    funext fun lam ↦ by simp only [map_smul, coe_cylSectorBasis, hbasis lam]
  exact (L.hasSum hs).unique (heq ▸ R.hasSum hs)

private lemma bConcat_assoc_eq {P₁ P₂ P₃ : ℕ} (c₁ : OrdPartition P₁) (c₂ : OrdPartition P₂)
    (c₃ : OrdPartition P₃) :
    bConcat (bConcat c₁ c₂) c₃ =
      (bConcat c₁ (bConcat c₂ c₃)).cast (Nat.add_assoc P₁ P₂ P₃).symm := by
  refine OrdPartition.ext (funext fun k ↦ ?_)
  simp only [OrdPartition.cast_apply]
  by_cases hk1 : k.1 < P₁
  · rw [bConcat_apply_lt _ _ (hk1.trans_le (Nat.le_add_right P₁ P₂)),
      bConcat_apply_lt _ _ hk1,
      bConcat_apply_lt _ _ (show (Fin.cast _ k).1 < P₁ by simpa [Fin.val_cast] using hk1)]
    rfl
  · by_cases hk2 : k.1 < P₁ + P₂
    · have hge1 := not_lt.mp hk1
      rw [bConcat_apply_lt _ _ hk2, bConcat_apply_ge _ _ hge1,
        bConcat_apply_ge _ _ (show P₁ ≤ (Fin.cast _ k).1 by simpa [Fin.val_cast] using hge1),
        bConcat_apply_lt _ _ (show (Fin.cast _ k).1 - P₁ < P₂ by simp [Fin.val_cast]; omega)]
      rfl
    · have hge1 := not_lt.mp hk1
      have hge2 := not_lt.mp hk2
      rw [bConcat_apply_ge _ _ hge2,
        bConcat_apply_ge _ _ (show P₁ ≤ (Fin.cast _ k).1 by simpa [Fin.val_cast] using hge1),
        bConcat_apply_ge _ _ (show P₂ ≤ (Fin.cast _ k).1 - P₁ by simp [Fin.val_cast]; omega),
        bConcat_lastVal]
      have hidx : (⟨(Fin.cast (Nat.add_assoc P₁ P₂ P₃) k).1 - P₁ - P₂,
          by simp [Fin.val_cast]; omega⟩ : Fin P₃) = ⟨k.1 - (P₁ + P₂), by omega⟩ :=
        Fin.ext (by simp [Fin.val_cast]; omega)
      rw [hidx]; omega

private lemma partConcat_assoc_eq {q P₁ P₂ P₃ : ℕ} (c₁ : OrdPartition P₁)
    (c₂ : OrdPartition P₂) (nu₁ : OrdPartition P₁) (nu₂ : OrdPartition P₂)
    (nu₃ : OrdPartition P₃) (h₁ : nu₁ ⪯ rootPart q P₁ c₁) (h₂ : nu₂ ⪯ rootPart q P₂ c₂) :
    partConcat q (bConcat c₁ c₂) (partConcat q c₁ nu₁ nu₂ h₁) nu₃
        (partConcat_domLE_rootPart q c₁ c₂ nu₁ nu₂ h₁ h₂) =
      (partConcat q c₁ nu₁ (partConcat q c₂ nu₂ nu₃ h₂) h₁).cast
        (Nat.add_assoc P₁ P₂ P₃).symm := by
  refine OrdPartition.ext (funext fun k ↦ ?_)
  simp only [OrdPartition.cast_apply]
  by_cases hk1 : k.1 < P₁
  · rw [partConcat_apply_lt _ _ _ _ _ (hk1.trans_le (Nat.le_add_right P₁ P₂)),
      partConcat_apply_lt _ _ _ _ _ hk1,
      partConcat_apply_lt _ _ _ _ _
        (show (Fin.cast _ k).1 < P₁ by simpa [Fin.val_cast] using hk1)]
    rfl
  · by_cases hk2 : k.1 < P₁ + P₂
    · have hge1 := not_lt.mp hk1
      rw [partConcat_apply_lt _ _ _ _ _ hk2, partConcat_apply_ge _ _ _ _ _ hge1,
        partConcat_apply_ge _ _ _ _ _
          (show P₁ ≤ (Fin.cast _ k).1 by simpa [Fin.val_cast] using hge1),
        partConcat_apply_lt _ _ _ _ _
          (show (Fin.cast _ k).1 - P₁ < P₂ by simp [Fin.val_cast]; omega)]
      rfl
    · have hge1 := not_lt.mp hk1
      have hge2 := not_lt.mp hk2
      rw [partConcat_apply_ge _ _ _ _ _ hge2,
        partConcat_apply_ge _ _ _ _ _
          (show P₁ ≤ (Fin.cast _ k).1 by simpa [Fin.val_cast] using hge1),
        partConcat_apply_ge _ _ _ _ _
          (show P₂ ≤ (Fin.cast _ k).1 - P₁ by simp [Fin.val_cast]; omega),
        bConcat_lastVal, mul_add]
      have hidx : (⟨(Fin.cast (Nat.add_assoc P₁ P₂ P₃) k).1 - P₁ - P₂,
          by simp [Fin.val_cast]; omega⟩ : Fin P₃) = ⟨k.1 - (P₁ + P₂), by omega⟩ :=
        Fin.ext (by simp [Fin.val_cast]; omega)
      rw [hidx]; omega

private lemma irredDecomp_append {q N₁ N₂ : ℕ} {b₁ mu₁ : OrdPartition N₁}
    {b₂ mu₂ : OrdPartition N₂} {L₁ L₂ : List ℕ} (hN₂ : 1 ≤ N₂)
    (hd₁ : IrredDecomp q b₁ mu₁ L₁) (hd₂ : IrredDecomp q b₂ mu₂ L₂) :
    IrredDecomp q (bConcat b₁ b₂) (partConcat q b₁ mu₁ mu₂ hd₁.parts_spec.2) (L₁ ++ L₂) := by
  induction hd₁ with
  | single hN₁ b₁ mu₁ hdom₁ hirr₁ =>
      exact IrredDecomp.cons rfl hN₁ hN₂ (bConcat b₁ b₂) (partConcat q b₁ mu₁ mu₂ hdom₁)
        b₁ mu₁ b₂ mu₂ hdom₁ hirr₁ (by ext i; rfl) (by ext i; rfl) hd₂
  | @cons M P₁ P₂ hP hP₁ hP₂ b₁' mu₁' c₁ nu₁ c₂ nu₂ hc₁ hcirr₁ hb₁ hmu₁ L₁' hrest ih =>
      subst hP
      have hc : ∀ {K : ℕ} (x : OrdPartition K), x.cast rfl = x := fun _ ↦ by ext i; rfl
      rw [hc] at hb₁ hmu₁
      subst hb₁; subst hmu₁
      exact IrredDecomp.cons (Nat.add_assoc P₁ P₂ N₂).symm hP₁ (by omega)
        (bConcat (bConcat c₁ c₂) b₂)
        (partConcat q (bConcat c₁ c₂) (partConcat q c₁ nu₁ nu₂ hc₁) mu₂
          (partConcat_domLE_rootPart q c₁ c₂ nu₁ nu₂ hc₁ hrest.parts_spec.2))
        c₁ nu₁ (bConcat c₂ b₂) (partConcat q c₂ nu₂ mu₂ hrest.parts_spec.2)
        hc₁ hcirr₁ (bConcat_assoc_eq c₁ c₂ b₂)
        (partConcat_assoc_eq c₁ c₂ nu₁ nu₂ mu₂ hc₁ hrest.parts_spec.2) ih

/-- Compatibility of `cylSectorCast` with `cylSegWavefn`. -/
theorem cylSegWavefn_cast_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {A B : ℕ}
    (h : A = B) (b : OrdPartition A) (seg : Segmentation A) :
    cylSectorCast q γ h (cylSegWavefn q γ b seg) = cylSegWavefn q γ (b.cast h) (seg.cast h) := by
  subst h; have hb : b.cast rfl = b := by ext i; rfl
  rw [seg.cast_rfl, hb]; simp

/-- Multiplicativity of `cylSegWavefn` under segmentation concatenation `s₁.append s₂` and void
concatenation `bConcat b₁ b₂` (`1 ≤ q`, all `N₁, N₂ : ℕ`). -/
theorem cylSegWavefn_append {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (s₁ : Segmentation N₁) (s₂ : Segmentation N₂) :
    cylSegWavefn q γ (bConcat b₁ b₂) (s₁.append s₂) =
      cylOdot q γ b₁ (cylSegWavefn q γ b₁ s₁) (cylSegWavefn q γ b₂ s₂) := by
  classical
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · obtain rfl := s₁.eq_empty
    have hu : cylSegWavefn q γ b₁ Segmentation.empty = cylWavefn q γ b₁ := by
      have h : ∀ {L : List ℕ} (_ : L = []) (hs : L.sum = 0),
          cylSectorCast q γ hs (cylSegWavefnList q γ L (b₁.cast hs.symm)) = cylWavefn q γ b₁ := by
        intro L hL; subst hL; intro hs
        rw [cylSegWavefnList_nil, cylSectorCast_trans, cylSectorCast_refl]
        congr 1
      exact h rfl Segmentation.empty.parts_sum
    have hs : Segmentation.empty.append s₂ = s₂.cast (Nat.zero_add N₂).symm :=
      Segmentation.ext (by simp)
    have hb : bConcat b₁ b₂ = b₂.cast (Nat.zero_add N₂).symm :=
      OrdPartition.ext (funext fun k ↦ by
        rw [bConcat_apply_ge b₁ b₂ (Nat.zero_le k.1), b₁.lastVal_zero, zero_add]
        exact congrArg b₂ (Fin.ext (by simp)))
    rw [hu, cylOdot_zero_left hq γ b₁, hs, hb, cylSegWavefn_cast_eq]
  · rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
    · obtain rfl := s₂.eq_empty
      have hv : cylSegWavefn q γ b₂ Segmentation.empty = cylWavefn q γ b₂ := by
        have h : ∀ {L : List ℕ} (_ : L = []) (hs : L.sum = 0),
            cylSectorCast q γ hs (cylSegWavefnList q γ L (b₂.cast hs.symm)) = cylWavefn q γ b₂ := by
          intro L hL; subst hL; intro hs
          rw [cylSegWavefnList_nil, cylSectorCast_trans, cylSectorCast_refl]
          congr 1
        exact h rfl Segmentation.empty.parts_sum
      have hs : s₁.append Segmentation.empty = s₁.cast (Nat.add_zero N₁).symm :=
        Segmentation.ext (by simp)
      have hb : bConcat b₁ b₂ = b₁.cast (Nat.add_zero N₁).symm :=
        OrdPartition.ext (funext fun k ↦ by
          rw [bConcat_apply_lt b₁ b₂ (by omega : k.1 < N₁)]
          exact congrArg b₁ (Fin.ext (by simp)))
      rw [hv, cylOdot_zero_right hq γ b₁ b₂, hs, hb, cylSegWavefn_cast_eq]
    · suffices hall : ∀ p : Segmentation N₁ × Segmentation N₂,
          cylSegWavefn q γ (bConcat b₁ b₂) (p.1.append p.2) =
            cylOdot q γ b₁ (cylSegWavefn q γ b₁ p.1) (cylSegWavefn q γ b₂ p.2) from
        hall (s₁, s₂)
      intro ⟨t₁, t₂⟩
      have hN12 : 1 ≤ N₁ + N₂ := by omega
      rw [cylSegWavefn_eq_sum_irredDecomp hq hN12 γ (bConcat b₁ b₂) (t₁.append t₂),
        cylSegWavefn_eq_sum_irredDecomp hq hN₁ γ b₁ t₁,
        cylSegWavefn_eq_sum_irredDecomp hq hN₂ γ b₂ t₂, clm_sum_apply₂]
      simp_rw [map_smul, smul_apply, smul_smul]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij
        (fun p _ ↦ ⟨partConcat q b₁ p.1.1 p.2.1 p.1.2,
          partConcat_domLE_rootPart q b₁ b₂ p.1.1 p.2.1 p.1.2 p.2.2⟩)
        (fun p hp ↦ by
          obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
          have hd₁ := (irredDecomp_iff_eq_canonicalSeg hN₁ p.1.2 t₁).mpr
            (Finset.mem_filter.mp hp₁).2
          have hd₂ := (irredDecomp_iff_eq_canonicalSeg hN₂ p.2.2 t₂).mpr
            (Finset.mem_filter.mp hp₂).2
          have hd := irredDecomp_append hN₂ hd₁ hd₂
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (irredDecomp_iff_eq_canonicalSeg hN12 _ (t₁.append t₂)).mp hd⟩)
        (fun p₁ _ p₂ _ heq ↦ by
          have hval := congrArg Subtype.val heq
          have h1 : p₁.1.1 = p₂.1.1 := OrdPartition.ext (funext fun i ↦ by
            have hi := congrArg (fun x : OrdPartition (N₁ + N₂) ↦ x (Fin.castAdd N₂ i)) hval
            simpa [Fin.castAdd_lt] using hi)
          have h2 : p₁.2.1 = p₂.2.1 := OrdPartition.ext (funext fun j ↦ by
            have hj := congrArg (fun x : OrdPartition (N₁ + N₂) ↦ x (Fin.natAdd N₁ j)) hval
            have hge : N₁ ≤ (Fin.natAdd N₁ j).1 := by simp [Fin.natAdd]
            rw [partConcat_apply_ge q b₁ p₁.1.1 p₁.2.1 p₁.1.2 hge,
              partConcat_apply_ge q b₁ p₂.1.1 p₂.2.1 p₂.1.2 hge] at hj
            have hj' : q * N₁ + b₁.lastVal + p₁.2.1 j = q * N₁ + b₁.lastVal + p₂.2.1 j := by
              simpa [Fin.natAdd] using hj
            exact Nat.add_left_cancel hj')
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        (fun y hy ↦ by
          have hcan : t₁.append t₂ = canonicalSeg q hN12 (bConcat b₁ b₂) y.2 :=
            (Finset.mem_filter.mp hy).2
          have hd : IrredDecomp q (bConcat b₁ b₂) y.1 (t₁.parts ++ t₂.parts) :=
            (irredDecomp_iff_eq_canonicalSeg hN12 y.2 (t₁.append t₂)).mpr hcan
          have hL₂_ne : t₂.parts ≠ [] := fun h0 ↦ by
            have hs := t₂.parts_sum; rw [h0, List.sum_nil] at hs; omega
          have hsplit : ∀ {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
              (c₁ : OrdPartition M₁) (c₂ : OrdPartition M₂) (L₁ L₂ : List ℕ)
              (hL₁ : ∀ m ∈ L₁, 1 ≤ m) (hL₂_ne : L₂ ≠ [])
              (hsum₁ : L₁.sum = M₁) (hsum₂ : L₂.sum = M₂)
              (mu : OrdPartition (M₁ + M₂)),
              IrredDecomp q (bConcat c₁ c₂) mu (L₁ ++ L₂) →
              ∃ (mu₁ : OrdPartition M₁) (mu₂ : OrdPartition M₂) (h₁ : mu₁ ⪯ rootPart q M₁ c₁),
                mu₂ ⪯ rootPart q M₂ c₂ ∧ IrredDecomp q c₁ mu₁ L₁ ∧ IrredDecomp q c₂ mu₂ L₂ ∧
                mu = partConcat q c₁ mu₁ mu₂ h₁ := by
            intro M₁ M₂ hM₁ hM₂ c₁ c₂ L₁ L₂ hL₁ hL₂_ne hsum₁ hsum₂ mu hd0
            induction L₁ generalizing M₁ c₁ mu with
            | nil => simp at hsum₁; omega
            | cons a as ihl =>
                rcases as with _ | ⟨a₂, as'⟩
                · simp only [List.sum_singleton] at hsum₁; subst hsum₁
                  simp only [List.singleton_append] at hd0
                  obtain ⟨P₂, hP, _, _, d₁, nu₁, d₂, nu₂, hd_dom, hdirr, hb_eq, hmu_eq, hrest⟩ :=
                    irredDecomp_cons_inv hL₂_ne hd0
                  have hP₂ : P₂ = M₂ := hrest.parts_spec.1.2.symm.trans hsum₂
                  subst hP₂
                  have hc_id : ∀ {K : ℕ} (x : OrdPartition K), x.cast rfl = x :=
                    fun _ ↦ by ext i; rfl
                  rw [hc_id] at hb_eq hmu_eq
                  have hd₁_eq : d₁ = c₁ := by
                    rw [← voidSegment_bConcat_left c₁ c₂, hb_eq, voidSegment_bConcat_left]
                  have hd₂_eq : d₂ = c₂ := by
                    rw [← voidSegment_bConcat_right c₁ c₂, hb_eq, voidSegment_bConcat_right]
                  subst hd₁_eq; subst hd₂_eq
                  exact ⟨nu₁, nu₂, hd_dom, hrest.parts_spec.2,
                    IrredDecomp.single hM₁ d₁ nu₁ hd_dom hdirr, hrest, hmu_eq⟩
                · have ha : 1 ≤ a := hL₁ a List.mem_cons_self
                  have has_pos : ∀ m ∈ a₂ :: as', 1 ≤ m :=
                    fun m hm ↦ hL₁ m (List.mem_cons_of_mem a hm)
                  set M₁' := (a₂ :: as').sum
                  have hM₁' : 1 ≤ M₁' := by
                    have := has_pos a₂ List.mem_cons_self
                    simp only [M₁', List.sum_cons]; omega
                  have hM₁_eq : a + M₁' = M₁ := by simp only [List.sum_cons] at hsum₁; exact hsum₁
                  subst hM₁_eq
                  simp only [List.cons_append] at hd0
                  obtain ⟨P₂, hP, _, _, d₁, nu₁, d₂, nu₂, hd_dom, hdirr, hb_eq, hmu_eq, hrest⟩ :=
                    irredDecomp_cons_inv (List.cons_ne_nil a₂ _) hd0
                  have hP₂ : P₂ = M₁' + M₂ := by
                    have hs := hrest.parts_spec.1.2
                    rw [← List.cons_append, List.sum_append, hsum₂] at hs
                    exact hs.symm
                  subst hP₂
                  let c₁_head : OrdPartition a :=
                    (voidSegment c₁ 0 a (Nat.le_add_right a M₁')).cast (Nat.sub_zero a)
                  let c₁_tail : OrdPartition M₁' :=
                    (voidSegment c₁ a (a + M₁') le_rfl).cast (Nat.add_sub_cancel_left a M₁')
                  have hc₁_split : bConcat c₁_head c₁_tail = c₁ := bConcat_voidSegment_eq c₁
                  have hb_assoc : bConcat c₁ c₂ =
                      (bConcat c₁_head (bConcat c₁_tail c₂)).cast hP := by
                    rw [← hc₁_split]; exact bConcat_assoc_eq c₁_head c₁_tail c₂
                  have hb_eq2 : bConcat d₁ d₂ = bConcat c₁_head (bConcat c₁_tail c₂) := by
                    refine OrdPartition.ext (funext fun k ↦ ?_)
                    have hk := congrArg (fun p : OrdPartition (a + M₁' + M₂) ↦
                      p (Fin.cast hP k)) (hb_eq.symm.trans hb_assoc)
                    simpa [OrdPartition.cast_apply] using hk
                  have hd₁_eq : d₁ = c₁_head := by
                    rw [← voidSegment_bConcat_left d₁ d₂, hb_eq2, voidSegment_bConcat_left]
                  have hd₂_eq : d₂ = bConcat c₁_tail c₂ := by
                    rw [← voidSegment_bConcat_right d₁ d₂, hb_eq2, voidSegment_bConcat_right]
                  subst hd₁_eq; subst hd₂_eq
                  obtain ⟨nu₁_t, mu₂, hdom_t, hdom₂, hd_tail, hd₂_out, hnu₂_eq⟩ :=
                    ihl hM₁' c₁_tail has_pos rfl nu₂ hrest
                  rw [← hc₁_split]
                  refine ⟨partConcat q c₁_head nu₁ nu₁_t hd_dom, mu₂,
                    partConcat_domLE_rootPart q c₁_head c₁_tail nu₁ nu₁_t hd_dom hdom_t,
                    hdom₂,
                    IrredDecomp.cons rfl ha hM₁' _ _ c₁_head nu₁ c₁_tail nu₁_t
                      hd_dom hdirr (by ext i; rfl) (by ext i; rfl) hd_tail,
                    hd₂_out, ?_⟩
                  rw [hmu_eq, hnu₂_eq]
                  refine OrdPartition.ext (funext fun k ↦ ?_)
                  have hk := congrArg (fun p : OrdPartition (a + M₁' + M₂) ↦ p k)
                    (partConcat_assoc_eq c₁_head c₁_tail nu₁ nu₁_t mu₂ hd_dom hdom_t).symm
                  simpa [OrdPartition.cast_apply] using hk
          obtain ⟨mu₁, mu₂, hdom₁, hdom₂, hd₁, hd₂, hy_eq⟩ :=
            hsplit hN₁ hN₂ b₁ b₂ t₁.parts t₂.parts t₁.parts_pos hL₂_ne
              t₁.parts_sum t₂.parts_sum y.1 hd
          refine ⟨(⟨mu₁, hdom₁⟩, ⟨mu₂, hdom₂⟩),
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (irredDecomp_iff_eq_canonicalSeg hN₁ hdom₁ t₁).mp hd₁⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (irredDecomp_iff_eq_canonicalSeg hN₂ hdom₂ t₂).mp hd₂⟩⟩,
            Subtype.ext hy_eq.symm⟩)
        fun p _ ↦ by
          rw [cylOdot_fromOrd hq γ b₁ p.1.1 p.2.1 p.1.2,
            cylCoeff_partConcat hq γ b₁ b₂ p.1.1 p.2.1 p.1.2 p.2.2, mul_comm]

/-- Squared norm of a segmented cylinder wavefunction equals the product of squared irreducible
segment norms (`1 ≤ q`, all `N : ℕ`). -/
theorem norm_sq_cylSegWavefn {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (seg : Segmentation N) :
    ‖cylSegWavefn q γ b seg‖ ^ 2 =
      segNormSqProd q γ seg.parts (b.cast seg.parts_sum.symm) := by
  rcases seg with ⟨Ns, hpos, rfl⟩
  rw [cylSegWavefn, LinearIsometry.norm_map]
  dsimp only
  generalize b.cast (rfl : Ns.sum = Ns.sum) = b'
  clear b
  induction Ns with
  | nil =>
      rw [cylSegWavefnList_nil, segNormSqProd_nil, LinearIsometry.norm_map,
        cylWavefn_zero_eq_orbital hq γ _,
        (orthonormal_cylSectorOrbital q γ 0).norm_eq_one, one_pow]
  | cons M rs ih =>
      rcases rs with _ | ⟨r, rs'⟩
      · rw [cylSegWavefnList_singleton, segNormSqProd_cons, segNormSqProd_nil,
          LinearIsometry.norm_map, mul_one]
        have hb1 : b'.cast List.sum_singleton =
            (voidSegment b' 0 M ((Nat.le_add_right M [].sum).trans List.sum_cons.ge)).cast
              (Nat.sub_zero M) :=
          OrdPartition.ext (funext fun i ↦ by
            simp only [OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply, lt_irrefl,
              false_and, ↓reduceDIte, Nat.sub_zero]
            exact congrArg b' (Fin.ext (by simp)))
        rw [hb1]
      · have hrs : ∀ m ∈ r :: rs', 1 ≤ m := fun m hm ↦ hpos m (List.mem_cons_of_mem M hm)
        rw [cylSegWavefnList_cons_cons, segNormSqProd_cons, LinearIsometry.norm_map,
          norm_sq_cylOdot_eq_mul γ _ _ _ (cylIrredWavefn_orbital_lt hq γ _), ih hrs]

/-- Multiplicativity of `‖cylSegWavefn‖²` under `Segmentation.append` (`1 ≤ q`). -/
theorem norm_sq_cylSegWavefn_append {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (s₁ : Segmentation N₁) (s₂ : Segmentation N₂) :
    ‖cylSegWavefn q γ (bConcat b₁ b₂) (s₁.append s₂)‖ ^ 2 =
      ‖cylSegWavefn q γ b₁ s₁‖ ^ 2 * ‖cylSegWavefn q γ b₂ s₂‖ ^ 2 := by
  rw [cylSegWavefn_append hq γ b₁ b₂ s₁ s₂]
  exact norm_sq_cylOdot_eq_mul γ b₁ _ _ (cylSegWavefn_orbital_lt hq γ b₁ s₁)

/-- Pythagorean identity for pairwise orthogonal finite sums in a complex inner product space. -/
theorem norm_sq_sum_orthogonal_finset {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (f : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i
    (fun j hj hji ↦ horth i hi j hj hji.symm) (fun h ↦ absurd hi h), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f i)).symm

/-- Norm-square renewal expansion `eq:normPsi` (`FQHS_as_MPS_CMP.tex`, line 481). -/
theorem norm_sq_cylWavefn_eq_sum_prod {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) :
    ‖cylWavefn q γ b‖ ^ 2 =
      ∑ seg : Segmentation N, segNormSqProd q γ seg.parts (b.cast seg.parts_sum.symm) := by
  rw [cylWavefn_eq_sum_segWavefn hq γ b,
    norm_sq_sum_orthogonal_finset Finset.univ (cylSegWavefn q γ b)
      (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
  exact Finset.sum_congr rfl fun seg _ ↦ norm_sq_cylSegWavefn hq γ b seg

/-- Norm-square orthogonal expansion of `cylWavefn` in terms of `‖cylSegWavefn‖²`. -/
theorem norm_sq_cylWavefn_eq_sum_segWavefn {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) :
    ‖cylWavefn q γ b‖ ^ 2 = ∑ seg : Segmentation N, ‖cylSegWavefn q γ b seg‖ ^ 2 := by
  rw [cylWavefn_eq_sum_segWavefn hq γ b]
  exact norm_sq_sum_orthogonal_finset Finset.univ (cylSegWavefn q γ b)
    (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)

end FactorizationTheorem

end Papers.arxiv_2601_12165

end
