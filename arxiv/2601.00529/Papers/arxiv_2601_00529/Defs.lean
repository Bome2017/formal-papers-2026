module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewoong Cheong, Hunseok Kang, Jinbeom Kim,
   "The Mattila-Sjölin problem for the k-distance over a finite field", arXiv:2601.00529,
   https://arxiv.org/abs/2601.00529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for the Finite-Field Mattila–Sjölin Problem for the $k$-Distance

This module defines the $k$-norm, $k$-distance sets, $k$-spheres, coordinate-slice decompositions,
Gauss and Kloosterman sum abbreviations, and conjecture/exponent predicates from
Cheong–Kang–Kim, *"The Mattila-Sjölin problem for the $k$-distance over a finite field"*
(`arXiv:2601.00529v1`).

## Main declarations

- `Papers.arxiv_2601_00529.standardDistSet`: standard quadratic distance set $\Delta(E)$
  on `Fin d → F`.
- `Papers.arxiv_2601_00529.zeroCount`, `Papers.arxiv_2601_00529.kNorm`,
  `Papers.arxiv_2601_00529.kDistSet`, `Papers.arxiv_2601_00529.kDistCount`: zero-coordinate
  count $\mathcal{Z}(x)$, $k$-norm $\|x\|_k$, $k$-distance set $D_k(E)$, and pair count
  $\nu_E(t)$.
- `Papers.arxiv_2601_00529.kSphere`, `Papers.arxiv_2601_00529.kSphereIndicator`: $k$-norm
  sphere $S_k^t$ and its complex indicator.
- `Papers.arxiv_2601_00529.coordSlice`, `Papers.arxiv_2601_00529.coordZeroSlice`,
  `Papers.arxiv_2601_00529.zeroCountOn`, `Papers.arxiv_2601_00529.quadNormSqOn`: coordinate
  slices $\mathcal{F}_I$, level sets $N_\alpha$, and subset-restricted quantities.
- `Papers.arxiv_2601_00529.stdChar`, `Papers.arxiv_2601_00529.stdCharShift`,
  `Papers.arxiv_2601_00529.gaussSumQuad`: finite-field characters and quadratic Gauss sums.
- `Papers.arxiv_2601_00529.IsStandardMSExponent`, `Papers.arxiv_2601_00529.IsKDistMSExponent`,
  `Papers.arxiv_2601_00529.KDistMSConjectureOdd`,
  `Papers.arxiv_2601_00529.KDistMSConjectureEven`: Mattila–Sjölin exponent admissibility and
  conjecture predicates, together with the sharp flat lower-bound witness
  $E = \mathbb{F}_q^{d-k} \times \{\mathbf{0}\}$.

## Source correspondence

- `20260101_MS_k-distance_Arxiv.tex` (`arXiv:2601.00529v1`):
  - : `standardDistSet`, `mem_standardDistSet_iff`.
  - , : `IsStandardMSExponent`, `IsKDistMSExponent`,
    `isStandardMSExponent_of_isKDistMSExponent`,
    `isStandardMSExponent_iff_isKDistMSExponent_self`.
  - : `zeroCount`, `kNorm`, `kNorm_self_eq_quadNormSq`, `kDistSet`,
    `kDistSet_subset_standardDistSet`, `coordSubspace_card`,
    `kDistSet_coordSubspace_eq_singleton_zero`.
  - : `KDistMSConjectureOdd`, `KDistMSConjectureEven`,
    `max_exponent_split`.
  - : `stdChar`, `stdCharShift`, `gaussSumQuad`.
  - , : `kSphere`, `kSphereIndicator`, `coordSlice`, `coordZeroSlice`,
    `disjoint_coordSlice`, `biUnion_coordSlice_eq_univ`,
    `biUnion_coordSlice_card_eq_coordZeroSlice`.

## Formalization Notes

- Section 2.1 states that the quadratic character $\eta$ satisfies "$\eta(c) = 1$ if $c$ is a
  square and $1$ otherwise" (`1` is a typo for `-1`; `quadraticChar F` has the intended
  $\pm 1$ values).
- Section 3.1 writes $x_\emptyset = (0, \ldots, 0) \in \mathbb{F}_q^d$ while using
  $\mathcal{Z}(m_I)$ over $I$ (including $I = \emptyset$); we define `zeroCountOn I m` directly as
  the number of indices $i \in I$ with $m_i = 0$.
-/

public section

namespace Papers.arxiv_2601_00529

open PaperLib.FiniteFieldDistance Finset

/-! ### Standard quadratic distance set and $k$-norm -/

section DistanceAndKNorm

variable {F : Type*} {d : ℕ}

/-- The standard quadratic distance set $\Delta(E) = \{\|x - y\| : x, y \in E\}$ on
`Fin d → F`. -/
def standardDistSet [CommRing F] (E : Set (Fin d → F)) : Set F :=
  {t : F | ∃ x ∈ E, ∃ y ∈ E, quadNormSq (x - y) = t}

/-- Definitional characterization of `standardDistSet`. -/
theorem standardDistSet_def [CommRing F] (E : Set (Fin d → F)) :
    standardDistSet E = {t : F | ∃ x ∈ E, ∃ y ∈ E, quadNormSq (x - y) = t} := by rfl

/-- Membership in `standardDistSet E`. -/
@[simp, grind =]
theorem mem_standardDistSet_iff [CommRing F] {E : Set (Fin d → F)} {t : F} :
    t ∈ standardDistSet E ↔ ∃ x ∈ E, ∃ y ∈ E, quadNormSq (x - y) = t := by rfl

/-- Number of zero coordinates $\mathcal{Z}(x) = |\{i \in \mathrm{Fin}\,d : x_i = 0\}|$. -/
def zeroCount [Zero F] [DecidableEq F] (x : Fin d → F) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ x i = 0).card

/-- Definitional formula for `zeroCount`. -/
theorem zeroCount_def [Zero F] [DecidableEq F] (x : Fin d → F) :
    zeroCount x = (Finset.univ.filter fun i : Fin d ↦ x i = 0).card := by rfl

/-- `zeroCount x` is at most the ambient dimension `d`. -/
theorem zeroCount_le [Zero F] [DecidableEq F] (x : Fin d → F) : zeroCount x ≤ d := by
  simpa [zeroCount_def] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i ↦ x i = 0)

/-- `zeroCount x = d` holds if and only if `x = 0`. -/
@[simp]
theorem zeroCount_eq_dim_iff [Zero F] [DecidableEq F] {x : Fin d → F} :
    zeroCount x = d ↔ x = 0 := by
  simpa [zeroCount_def, funext_iff] using
    (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin d))) (p := fun i ↦ x i = 0))

/-- `zeroCount (0 : Fin d → F)` equals `d`. -/
@[simp]
theorem zeroCount_zero [Zero F] [DecidableEq F] : zeroCount (0 : Fin d → F) = d :=
  zeroCount_eq_dim_iff.mpr rfl

/-- Negation preserves `zeroCount`. -/
@[simp]
theorem zeroCount_neg [AddGroup F] [DecidableEq F] (x : Fin d → F) :
    zeroCount (-x) = zeroCount x := by
  simp [zeroCount_def]

/-- `zeroCount (x - y) = zeroCount (y - x)`. -/
theorem zeroCount_sub_comm [AddCommGroup F] [DecidableEq F] (x y : Fin d → F) :
    zeroCount (x - y) = zeroCount (y - x) := by
  rw [← zeroCount_neg (x - y), neg_sub]

/-- The $k$-norm $\|x\|_k$ on `Fin d → F`: equals `quadNormSq x` when `zeroCount x ≤ k - 1`
(with `1 ≤ k`, equivalently `zeroCount x < k`) and `0` otherwise. -/
def kNorm [CommSemiring F] [DecidableEq F] (k : ℕ) (x : Fin d → F) : F :=
  if 1 ≤ k ∧ zeroCount x ≤ k - 1 then quadNormSq x else 0

/-- Definitional formula for `kNorm`. -/
theorem kNorm_def [CommSemiring F] [DecidableEq F] (k : ℕ) (x : Fin d → F) :
    kNorm k x = if 1 ≤ k ∧ zeroCount x ≤ k - 1 then quadNormSq x else 0 := by rfl

/-- For `1 ≤ k`, `kNorm k x` equals `if zeroCount x < k then quadNormSq x else 0`. -/
@[simp, grind =]
theorem kNorm_eq_ite_lt [CommSemiring F] [DecidableEq F] {k : ℕ} (hk : 1 ≤ k) (x : Fin d → F) :
    kNorm k x = if zeroCount x < k then quadNormSq x else 0 := by
  rw [kNorm_def]
  have hiff : (1 ≤ k ∧ zeroCount x ≤ k - 1) ↔ zeroCount x < k := by omega
  rw [if_congr hiff rfl rfl]

/-- Evaluation of `kNorm k x` when `zeroCount x < k`. -/
theorem kNorm_eq_quadNormSq_of_lt [CommSemiring F] [DecidableEq F] {k : ℕ} {x : Fin d → F}
    (hx : zeroCount x < k) : kNorm k x = quadNormSq x := by
  rw [kNorm_eq_ite_lt (by omega) x]
  simp [hx]

/-- Evaluation of `kNorm k x` when `k ≤ zeroCount x`. -/
theorem kNorm_eq_zero_of_le [CommSemiring F] [DecidableEq F] {k : ℕ} {x : Fin d → F}
    (hx : k ≤ zeroCount x) : kNorm k x = 0 := by
  rw [kNorm_def]
  split_ifs with h
  · omega
  · rfl

/-- At `k = d` (with `1 ≤ d`), the $k$-norm coincides with the standard quadratic norm. -/
theorem kNorm_self_eq_quadNormSq [CommSemiring F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → F) : kNorm d x = quadNormSq x := by
  rw [kNorm_eq_ite_lt hd]
  split_ifs with hx
  · rfl
  · have hle := zeroCount_le x
    have heq : zeroCount x = d := by omega
    rw [zeroCount_eq_dim_iff.mp heq, quadNormSq_zero]

/-- `kNorm k 0 = 0`. -/
@[simp]
theorem kNorm_zero [CommSemiring F] [DecidableEq F] (k : ℕ) :
    kNorm k (0 : Fin d → F) = 0 := by
  rw [kNorm_def]
  split_ifs <;> simp

/-- Negation preserves `kNorm`. -/
@[simp]
theorem kNorm_neg [CommRing F] [DecidableEq F] (k : ℕ) (x : Fin d → F) :
    kNorm k (-x) = kNorm k x := by
  simp [kNorm_def]

/-- `kNorm k (x - y) = kNorm k (y - x)`. -/
theorem kNorm_sub_comm [CommRing F] [DecidableEq F] (k : ℕ) (x y : Fin d → F) :
    kNorm k (x - y) = kNorm k (y - x) := by
  rw [← kNorm_neg k (x - y), neg_sub]

/-- The $k$-distance set $D_k(E) = \{\|x - y\|_k : x, y \in E\}$. -/
def kDistSet [CommRing F] [DecidableEq F] (k : ℕ) (E : Set (Fin d → F)) : Set F :=
  {t : F | ∃ x ∈ E, ∃ y ∈ E, kNorm k (x - y) = t}

/-- Definitional characterization of `kDistSet`. -/
theorem kDistSet_def [CommRing F] [DecidableEq F] (k : ℕ) (E : Set (Fin d → F)) :
    kDistSet k E = {t : F | ∃ x ∈ E, ∃ y ∈ E, kNorm k (x - y) = t} := by rfl

/-- Membership in `kDistSet k E`. -/
@[simp, grind =]
theorem mem_kDistSet_iff [CommRing F] [DecidableEq F] {k : ℕ} {E : Set (Fin d → F)} {t : F} :
    t ∈ kDistSet k E ↔ ∃ x ∈ E, ∃ y ∈ E, kNorm k (x - y) = t := by rfl

/-- For every subset $E \subset F^d$ and every $k$, $D_k(E) \subset \Delta(E)$. -/
theorem kDistSet_subset_standardDistSet [CommRing F] [DecidableEq F] (k : ℕ)
    (E : Set (Fin d → F)) : kDistSet k E ⊆ standardDistSet E := by
  rintro t ⟨x, hx, y, hy, rfl⟩
  rw [kNorm_def]
  split_ifs
  · exact ⟨x, hx, y, hy, rfl⟩
  · exact ⟨x, hx, x, hx, by simp⟩

/-- At $k = d$ (`1 ≤ d`), $D_d(E) = \Delta(E)$. -/
@[simp]
theorem kDistSet_self_eq_standardDistSet [CommRing F] [DecidableEq F] (hd : 1 ≤ d)
    (E : Set (Fin d → F)) : kDistSet d E = standardDistSet E := by
  ext t
  simp [kNorm_self_eq_quadNormSq hd]

/-- The multiplicity $\nu_E(t) = |\{(x, y) \in E \times E : \|x - y\|_k = t\}|$ of a
$k$-distance $t$ in a finite subset $E \subset F^d$. -/
def kDistCount [CommRing F] [DecidableEq F] (k : ℕ) (t : F) (E : Finset (Fin d → F)) : ℕ :=
  ((E ×ˢ E).filter fun p ↦ kNorm k (p.1 - p.2) = t).card

/-- Definitional formula for `kDistCount`. -/
theorem kDistCount_def [CommRing F] [DecidableEq F] (k : ℕ) (t : F) (E : Finset (Fin d → F)) :
    kDistCount k t E = ((E ×ˢ E).filter fun p ↦ kNorm k (p.1 - p.2) = t).card := by rfl

/-- `0 < kDistCount k t E` if and only if $t \in D_k(E)$. -/
theorem kDistCount_pos_iff [CommRing F] [DecidableEq F] {k : ℕ} {t : F}
    {E : Finset (Fin d → F)} :
    0 < kDistCount k t E ↔ t ∈ kDistSet k (E : Set (Fin d → F)) := by
  rw [kDistCount_def, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_coe, Prod.exists,
    mem_kDistSet_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, ht⟩; exact ⟨x, hx, y, hy, ht⟩
  · rintro ⟨x, hx, y, hy, ht⟩; exact ⟨x, y, ⟨hx, hy⟩, ht⟩

/-- $D_k(E) = F$ if and only if $\nu_E(t) > 0$ for all $t \in F$. -/
theorem kDistSet_eq_univ_iff [CommRing F] [DecidableEq F] {k : ℕ} {E : Finset (Fin d → F)} :
    kDistSet k (E : Set (Fin d → F)) = Set.univ ↔ ∀ t : F, 0 < kDistCount k t E := by
  simp only [Set.eq_univ_iff_forall, kDistCount_pos_iff]

/-- If $E$ is nonempty then $\nu_E(0) > 0$. -/
theorem kDistCount_zero_pos_of_nonempty [CommRing F] [DecidableEq F] (k : ℕ)
    {E : Finset (Fin d → F)} (hE : E.Nonempty) : 0 < kDistCount k 0 E := by
  rw [kDistCount_pos_iff]
  obtain ⟨x, hx⟩ := hE
  exact ⟨x, hx, x, hx, by simp⟩

end DistanceAndKNorm

/-! ### Spheres, coordinate slices, and restricted quantities -/

section SpheresAndSlices

variable {F : Type*} {d : ℕ}

/-- The $k$-sphere $S_k^t = \{x \in F^d : \|x\|_k = t\}$ of radius $t$. -/
def kSphere [CommSemiring F] [Fintype F] [DecidableEq F] (d k : ℕ) (t : F) :
    Finset (Fin d → F) :=
  Finset.univ.filter fun x ↦ kNorm k x = t

/-- Definitional formula for `kSphere`. -/
theorem kSphere_def [CommSemiring F] [Fintype F] [DecidableEq F] (d k : ℕ) (t : F) :
    kSphere d k t = Finset.univ.filter fun x ↦ kNorm k x = t := by rfl

/-- Membership in `kSphere d k t`. -/
@[simp, grind =]
theorem mem_kSphere_iff [CommSemiring F] [Fintype F] [DecidableEq F] {k : ℕ} {t : F}
    {x : Fin d → F} : x ∈ kSphere d k t ↔ kNorm k x = t := by
  simp [kSphere_def]

/-- Complex indicator function $S_k^t(x)$ of the $k$-sphere of radius $t$. -/
def kSphereIndicator [CommSemiring F] [DecidableEq F] (k : ℕ) (t : F) (x : Fin d → F) : ℂ :=
  if kNorm k x = t then 1 else 0

/-- Definitional formula for `kSphereIndicator`. -/
theorem kSphereIndicator_def [CommSemiring F] [DecidableEq F] (k : ℕ) (t : F) :
    kSphereIndicator k t = fun x : Fin d → F ↦ if kNorm k x = t then 1 else 0 := by rfl

/-- Pointwise evaluation of `kSphereIndicator`. -/
@[simp, grind =]
theorem kSphereIndicator_apply [CommSemiring F] [DecidableEq F] (k : ℕ) (t : F)
    (x : Fin d → F) :
    kSphereIndicator k t x = if kNorm k x = t then 1 else 0 := by rfl

/-- The coordinate slice $\mathcal{F}_I = \{x \in F^d : x_i \neq 0 \iff i \in I\}$. -/
def coordSlice [Zero F] [Fintype F] [DecidableEq F] (I : Finset (Fin d)) :
    Finset (Fin d → F) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin d, x i ≠ 0 ↔ i ∈ I

/-- Definitional formula for `coordSlice`. -/
theorem coordSlice_def [Zero F] [Fintype F] [DecidableEq F] (I : Finset (Fin d)) :
    coordSlice (F := F) I = Finset.univ.filter fun x ↦ ∀ i : Fin d, x i ≠ 0 ↔ i ∈ I := by rfl

/-- Membership in `coordSlice I`. -/
@[simp, grind =]
theorem mem_coordSlice_iff [Zero F] [Fintype F] [DecidableEq F] {I : Finset (Fin d)}
    {x : Fin d → F} :
    x ∈ coordSlice I ↔ ∀ i : Fin d, x i ≠ 0 ↔ i ∈ I := by
  simp [coordSlice_def]

/-- `coordSlice ∅ = {0}`. -/
@[simp]
theorem coordSlice_empty [Zero F] [Fintype F] [DecidableEq F] :
    coordSlice (F := F) (d := d) ∅ = {0} := by
  ext x
  simp [funext_iff]

/-- Every $x \in \mathcal{F}_I$ has `zeroCount x = d - I.card`. -/
theorem zeroCount_of_mem_coordSlice [Zero F] [Fintype F] [DecidableEq F] {I : Finset (Fin d)}
    {x : Fin d → F} (hx : x ∈ coordSlice I) : zeroCount x = d - I.card := by
  rw [zeroCount_def]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ x i = 0) = Iᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    simpa using (mem_coordSlice_iff.mp hx i).not
  rw [hfilt, Finset.card_compl, Fintype.card_fin]

/-- Different subsets $I \neq J$ yield disjoint slices $\mathcal{F}_I$ and $\mathcal{F}_J$. -/
theorem disjoint_coordSlice [Zero F] [Fintype F] [DecidableEq F] {I J : Finset (Fin d)}
    (hIJ : I ≠ J) : Disjoint (coordSlice (F := F) I) (coordSlice J) := by
  rw [Finset.disjoint_left]
  intro x hxI hxJ
  apply hIJ
  ext i
  rw [← mem_coordSlice_iff.mp hxI i, mem_coordSlice_iff.mp hxJ i]

/-- $F^d$ is the disjoint union $\bigsqcup_{I \subseteq [d]} \mathcal{F}_I$. -/
theorem biUnion_coordSlice_eq_univ [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.univ : Finset (Finset (Fin d))).biUnion (coordSlice (F := F)) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_coordSlice_iff, iff_true]
  exact ⟨Finset.univ.filter fun i ↦ x i ≠ 0, fun i ↦ by simp⟩

/-- The level set $N_\alpha = \{x \in F^d : \mathcal{Z}(x) = \alpha\}$. -/
def coordZeroSlice [Zero F] [Fintype F] [DecidableEq F] (d α : ℕ) : Finset (Fin d → F) :=
  Finset.univ.filter fun x ↦ zeroCount x = α

/-- Definitional formula for `coordZeroSlice`. -/
theorem coordZeroSlice_def [Zero F] [Fintype F] [DecidableEq F] (d α : ℕ) :
    coordZeroSlice (F := F) d α = Finset.univ.filter fun x ↦ zeroCount x = α := by rfl

/-- Membership in `coordZeroSlice d α`. -/
@[simp, grind =]
theorem mem_coordZeroSlice_iff [Zero F] [Fintype F] [DecidableEq F] {α : ℕ} {x : Fin d → F} :
    x ∈ coordZeroSlice d α ↔ zeroCount x = α := by
  simp [coordZeroSlice_def]

/-- Partition of $N_\alpha$ into slices $\mathcal{F}_I$ with $|I| = d - \alpha$. -/
theorem biUnion_coordSlice_card_eq_coordZeroSlice [Zero F] [Fintype F] [DecidableEq F]
    {α : ℕ} (hα : α ≤ d) :
    ((Finset.univ : Finset (Finset (Fin d))).filter fun I ↦ I.card = d - α).biUnion
        (coordSlice (F := F)) =
      coordZeroSlice d α := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_coordSlice_iff, mem_coordZeroSlice_iff]
  constructor
  · rintro ⟨I, hIcard, hxI⟩
    have hz := zeroCount_of_mem_coordSlice (mem_coordSlice_iff.mpr hxI)
    omega
  · intro hzx
    refine ⟨Finset.univ.filter fun i ↦ x i ≠ 0, ?_, fun i ↦ by simp⟩
    have hcomp : (Finset.univ.filter fun i : Fin d ↦ x i ≠ 0) =
        (Finset.univ.filter fun i : Fin d ↦ x i = 0)ᶜ := by
      ext i; simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin, ← zeroCount_def, hzx]

/-- Cardinality of a coordinate slice $\mathcal{F}_I$: $|\mathcal{F}_I| = (|F| - 1)^{|I|}$. -/
theorem card_coordSlice [Zero F] [Fintype F] [DecidableEq F] (I : Finset (Fin d)) :
    (coordSlice (F := F) I).card = (Fintype.card F - 1) ^ I.card := by
  let e : coordSlice (F := F) I ≃ ((i : I) → {a : F // a ≠ 0}) :=
    { toFun := fun x i ↦ ⟨x.1 i.1, (mem_coordSlice_iff.mp x.2 i.1).mpr i.2⟩
      invFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ I then (f ⟨i, hi⟩).1 else 0, by
        rw [mem_coordSlice_iff]
        intro i
        by_cases hi : i ∈ I
        · simp [hi, (f ⟨i, hi⟩).2]
        · simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ I
        · simp [hi]
        · have hxi : x i = 0 := by
            by_contra hne
            exact hi ((mem_coordSlice_iff.mp hx i).mp hne)
          simp [hi, hxi]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  rw [← Fintype.card_coe (coordSlice (F := F) I), Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_coe]
  have hne0 : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hne0]

/-- Cardinality of $N_\alpha$: $|N_\alpha| = \binom{d}{\alpha} (|F| - 1)^{d - \alpha}$ for
$\alpha \le d$. -/
theorem card_coordZeroSlice [Zero F] [Fintype F] [DecidableEq F] {α : ℕ} (hα : α ≤ d) :
    (coordZeroSlice (F := F) d α).card = d.choose α * (Fintype.card F - 1) ^ (d - α) := by
  rw [← biUnion_coordSlice_card_eq_coordZeroSlice hα,
    Finset.card_biUnion (fun I _ J _ hIJ ↦ disjoint_coordSlice hIJ)]
  simp_rw [card_coordSlice]
  have hsum :
      (∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          (Fintype.card F - 1) ^ I.card) =
        ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          (Fintype.card F - 1) ^ (d - α) :=
    Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
  rw [hsum, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun I : Finset (Fin d) ↦ I.card = d - α).card =
      d.choose (d - α) := by
    simp [Fintype.card_fin]
  rw [hcard, Nat.choose_symm hα]

/-- Number of coordinates $i \in I$ where $m_i = 0$, corresponding to $\mathcal{Z}(m_I)$. -/
def zeroCountOn [Zero F] [DecidableEq F] (I : Finset (Fin d)) (m : Fin d → F) : ℕ :=
  (I.filter fun i ↦ m i = 0).card

/-- Definitional formula for `zeroCountOn`. -/
theorem zeroCountOn_def [Zero F] [DecidableEq F] (I : Finset (Fin d)) (m : Fin d → F) :
    zeroCountOn I m = (I.filter fun i ↦ m i = 0).card := by rfl

/-- `zeroCountOn I m ≤ I.card`. -/
theorem zeroCountOn_le [Zero F] [DecidableEq F] (I : Finset (Fin d)) (m : Fin d → F) :
    zeroCountOn I m ≤ I.card :=
  Finset.card_filter_le I (fun i ↦ m i = 0)

/-- `zeroCountOn ∅ m = 0`. -/
@[simp]
theorem zeroCountOn_empty [Zero F] [DecidableEq F] (m : Fin d → F) :
    zeroCountOn (∅ : Finset (Fin d)) m = 0 := by
  simp [zeroCountOn_def]

/-- `zeroCountOn I 0 = I.card`. -/
@[simp]
theorem zeroCountOn_zero [Zero F] [DecidableEq F] (I : Finset (Fin d)) :
    zeroCountOn I (0 : Fin d → F) = I.card := by
  simp [zeroCountOn_def]

/-- `zeroCountOn Finset.univ m = zeroCount m`. -/
@[simp]
theorem zeroCountOn_univ [Zero F] [DecidableEq F] (m : Fin d → F) :
    zeroCountOn Finset.univ m = zeroCount m := by rfl

/-- Restricted quadratic norm $\|m_J\| = \sum_{j \in J} m_j^2$. -/
def quadNormSqOn [CommSemiring F] (J : Finset (Fin d)) (m : Fin d → F) : F :=
  ∑ j ∈ J, m j ^ 2

/-- Definitional formula for `quadNormSqOn`. -/
theorem quadNormSqOn_def [CommSemiring F] (J : Finset (Fin d)) (m : Fin d → F) :
    quadNormSqOn J m = ∑ j ∈ J, m j ^ 2 := by rfl

@[simp]
theorem quadNormSqOn_empty [CommSemiring F] (m : Fin d → F) :
    quadNormSqOn (∅ : Finset (Fin d)) m = 0 := by
  simp [quadNormSqOn_def]

end SpheresAndSlices

/-! ### Finite-field characters and Gauss sums -/

section Characters

variable (F : Type*) [Field F] [Finite F]

/-- The canonical additive character $\chi_1(c) = e^{2\pi i \mathrm{Tr}(c)/p}$ on $F$. -/
noncomputable abbrev stdChar : AddChar F ℂ :=
  AddChar.FiniteField.stdAddChar F

/-- The shifted additive character $\chi_b(c) = \chi_1(bc)$ for $b \in F$. -/
noncomputable abbrev stdCharShift (b : F) : AddChar F ℂ :=
  (stdChar F).mulShift b

end Characters

section GaussSumDef

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The Gauss sum $\mathcal{G}(\eta, e) = \sum_{c \in F^\times} \eta(c) e(c)$ associated to the
quadratic character $\eta$ and an additive character $e : F \to \mathbb{C}^\times$. -/
noncomputable def gaussSumQuad (e : AddChar F ℂ) : ℂ :=
  gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e

/-- Definitional formula for `gaussSumQuad`. -/
theorem gaussSumQuad_def (e : AddChar F ℂ) :
    gaussSumQuad F e = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e := by
  rfl

end GaussSumDef

/-! ### Exponent admissibility, conjectures, and the flat counterexample -/

section ConjectureAndWitness

/-- An exponent $\beta > 0$ is admissible for the finite-field Mattila–Sjölin problem in
dimension $d$ if there exists $C > 0$ (independent of $q = |F|$ and $E$) such that every subset
$E \subset F^d$ over an odd-characteristic finite field $F$ with $|E| \ge C |F|^\beta$ satisfies
$\Delta(E) = F$. -/
def IsStandardMSExponent (d : ℕ) (β : ℝ) : Prop :=
  0 < β ∧ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ringChar F ≠ 2 → ∀ E : Finset (Fin d → F),
      C * (Fintype.card F : ℝ) ^ β ≤ (E.card : ℝ) →
      standardDistSet (E : Set (Fin d → F)) = Set.univ

/-- Definitional equivalence for `IsStandardMSExponent`. -/
theorem isStandardMSExponent_def (d : ℕ) (β : ℝ) :
    IsStandardMSExponent d β ↔
      0 < β ∧ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ E : Finset (Fin d → F),
          C * (Fintype.card F : ℝ) ^ β ≤ (E.card : ℝ) →
          standardDistSet (E : Set (Fin d → F)) = Set.univ := by rfl

/-- An exponent $\gamma > 0$ is admissible for the $k$-distance Mattila–Sjölin problem in
dimension $d$ if there exists $C > 0$ (independent of $q = |F|$ and $E$) such that every subset
$E \subset F^d$ over an odd-characteristic finite field $F$ with $|E| \ge C |F|^\gamma$ satisfies
$D_k(E) = F$. -/
def IsKDistMSExponent (d k : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ringChar F ≠ 2 → ∀ E : Finset (Fin d → F),
      C * (Fintype.card F : ℝ) ^ γ ≤ (E.card : ℝ) →
      kDistSet k (E : Set (Fin d → F)) = Set.univ

/-- Definitional equivalence for `IsKDistMSExponent`. -/
theorem isKDistMSExponent_def (d k : ℕ) (γ : ℝ) :
    IsKDistMSExponent d k γ ↔
      0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ E : Finset (Fin d → F),
          C * (Fintype.card F : ℝ) ^ γ ≤ (E.card : ℝ) →
          kDistSet k (E : Set (Fin d → F)) = Set.univ := by rfl

/-- Any admissible exponent for the $k$-distance Mattila–Sjölin problem is also admissible for the
standard Mattila–Sjölin problem, since $D_k(E) \subset \Delta(E)$. -/
theorem isStandardMSExponent_of_isKDistMSExponent {d k : ℕ} {γ : ℝ}
    (h : IsKDistMSExponent d k γ) : IsStandardMSExponent d γ := by
  rcases h with ⟨hγ, C, hC, hmain⟩
  refine ⟨hγ, C, hC, fun F _ _ _ hF E hE ↦ ?_⟩
  exact Set.eq_univ_of_subset (kDistSet_subset_standardDistSet k _) (hmain F hF E hE)

/-- For $1 \le d$, `IsStandardMSExponent d γ` coincides with `IsKDistMSExponent d d γ`. -/
theorem isStandardMSExponent_iff_isKDistMSExponent_self {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) :
    IsStandardMSExponent d γ ↔ IsKDistMSExponent d d γ := by
  simp only [isStandardMSExponent_def, isKDistMSExponent_def, kDistSet_self_eq_standardDistSet hd]

/-- Odd-dimensional part of the finite-field $k$-distance Mattila–Sjölin conjecture. -/
def KDistMSConjectureOdd : Prop :=
  ∀ d : ℕ, 2 ≤ d → Odd d → ∀ k : ℕ, 1 ≤ k → k ≤ d →
    IsKDistMSExponent d k (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ)))

/-- Definitional characterization of `KDistMSConjectureOdd`. -/
theorem kDistMSConjectureOdd_def :
    KDistMSConjectureOdd ↔
      ∀ d : ℕ, 2 ≤ d → Odd d → ∀ k : ℕ, 1 ≤ k → k ≤ d →
        IsKDistMSExponent d k (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))) := by rfl

/-- Even-dimensional part of the finite-field $k$-distance Mattila–Sjölin conjecture. -/
def KDistMSConjectureEven : Prop :=
  ∀ d : ℕ, 2 ≤ d → Even d → ∀ k : ℕ, 1 ≤ k → k ≤ d →
    IsKDistMSExponent d k (max ((d : ℝ) / 2) ((d : ℝ) - (k : ℝ)))

/-- Definitional characterization of `KDistMSConjectureEven`. -/
theorem kDistMSConjectureEven_def :
    KDistMSConjectureEven ↔
      ∀ d : ℕ, 2 ≤ d → Even d → ∀ k : ℕ, 1 ≤ k → k ≤ d →
        IsKDistMSExponent d k (max ((d : ℝ) / 2) ((d : ℝ) - (k : ℝ))) := by rfl

/-- Split formula for the main exponent $\max\{(d+1)/2, d - k\}$ in the introduction. -/
theorem max_exponent_split (d k : ℕ) :
    max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ)) =
      if (((d : ℝ) - 1) / 2 ≤ (k : ℝ)) then ((d : ℝ) + 1) / 2 else (d : ℝ) - (k : ℝ) := by
  split_ifs with h
  · exact max_eq_left (by linarith)
  · have hlt : (k : ℝ) < ((d : ℝ) - 1) / 2 := lt_of_not_ge h
    exact max_eq_right (by linarith)

/-- The coordinate subspace $E_{d,k} = \{x \in F^d : \forall i \ge d - k, x_i = 0\}$
corresponding to $F^{d-k} \times \{\mathbf{0}\}$. -/
def coordSubspace (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (d k : ℕ) :
    Finset (Fin d → F) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin d, d - k ≤ i.1 → x i = 0

/-- Cardinality of $F^{d-k} \times \{\mathbf{0}\}$ is $|F|^{d-k}$ for $k \le d$. -/
theorem coordSubspace_card {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {d k : ℕ}
    (hk : k ≤ d) :
    (coordSubspace F d k).card = Fintype.card F ^ (d - k) := by
  let e : coordSubspace F d k ≃ (Fin (d - k) → F) :=
    { toFun := fun x j ↦ x.1 ⟨j.1, by omega⟩
      invFun := fun y ↦ ⟨fun i ↦ if hi : i.1 < d - k then y ⟨i.1, hi⟩ else 0, by
        rw [coordSubspace, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
        have hnot : ¬ i.1 < d - k := by omega
        simp [hnot]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i.1 < d - k
        · simp [hi]
        · rw [coordSubspace, Finset.mem_filter] at hx
          have hx0 := hx.2 i (by omega)
          simp [hi, hx0]
      right_inv := fun y ↦ by
        ext j
        simp [j.2] }
  rw [← Fintype.card_coe (coordSubspace F d k), Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin]

/-- For $E = F^{d-k} \times \{\mathbf{0}\}$ ($1 \le k \le d$), every difference $x - y$ has at
least $k$ zero coordinates, so $D_k(E) = \{0\} \neq F$ (showing the exponent cannot be
lowered below $d - k$). -/
theorem kDistSet_coordSubspace_eq_singleton_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    kDistSet k (coordSubspace F d k : Set (Fin d → F)) = {0} ∧
      kDistSet k (coordSubspace F d k : Set (Fin d → F)) ≠ Set.univ := by
  have h0mem : (0 : Fin d → F) ∈ coordSubspace F d k := by
    simp [coordSubspace]
  have hsub : kDistSet k (coordSubspace F d k : Set (Fin d → F)) = {0} := by
    ext t
    simp only [mem_kDistSet_iff, Set.mem_singleton_iff, Finset.mem_coe, coordSubspace,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hcard : k ≤ zeroCount (x - y) := by
        have hsub_idx : (Finset.univ.filter fun i : Fin d ↦ d - k ≤ i.1) ⊆
            Finset.univ.filter fun i : Fin d ↦ (x - y) i = 0 := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simp [hx i hi, hy i hi]
        have hcard_tail : (Finset.univ.filter fun i : Fin d ↦ d - k ≤ i.1).card = k := by
          have hbij : (Finset.univ.filter fun i : Fin d ↦ d - k ≤ i.1).card =
              (Finset.univ : Finset (Fin k)).card := by
            refine Finset.card_bij (fun i _ ↦ ⟨i.1 - (d - k), by omega⟩)
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
            · intro i hi j hj hij
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
              have hij' : i.1 - (d - k) = j.1 - (d - k) := Fin.mk.inj hij
              ext
              omega
            · intro j _
              refine ⟨⟨d - k + j.1, by omega⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              · ext; simp
          simpa using hbij
        rw [← hcard_tail, zeroCount_def]
        exact Finset.card_le_card hsub_idx
      exact kNorm_eq_zero_of_le hcard
    · rintro rfl
      exact ⟨0, fun _ _ ↦ rfl, 0, fun _ _ ↦ rfl, by simp⟩
  refine ⟨hsub, ?_⟩
  intro huniv
  have h1mem : (1 : F) ∈ ({0} : Set F) := by
    rw [← hsub, huniv]
    trivial
  exact one_ne_zero (Set.mem_singleton_iff.mp h1mem)

end ConjectureAndWitness

end Papers.arxiv_2601_00529

end
