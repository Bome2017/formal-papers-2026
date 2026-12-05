module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.FixedPointExampleBase
public import Papers.arxiv_2602_22643.FactorShiftEntropy
public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The String $E$, Base Subshift $(B, \sigma)$, and Mean Dimension $\ge 1/4$

This module formalizes Section 6.1b ("The base $(B, \sigma)$") and Section 6.2 (lower bound on the
mean dimension of $(B, \sigma)$) of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension,
and weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms:

- the two-sided string $E = \prod_{i \in \mathbb{Z}} F_i \subseteq I^\mathbb{Z}$ (`stringE`), its
  shift orbit `baseOrbit`, and its orbit closure $B = \overline{\bigcup_{k \in \mathbb{Z}}
  \sigma^k(E)}$ (`baseSetB`, bundled as `BaseSubshift`);
- uniform transfer of $(2n + 1)$ consecutive $-1$ entries across arbitrary blocks of length
  $4 \cdot 3^n + 1$ to every $q \in B$ (`exists_negOne_run_of_mem_baseSetB`);
- membership and uniqueness of the fixed point $\{-1\}^\mathbb{Z} \in B$
  (`allNegOne_mem_baseSetB`, `baseShift_eq_self_iff`), together with a non-fixed point
  `q ∈ B` whose non-negative tail is identically $-1$ (`exists_baseSubshift_tail_negOne`);
- the compatible dyadic metric `baseDist` on `BaseSubshift`, explicit continuous
  distance-increasing cube embeddings $[0, 1]^{p_{k+1}} \to (B, \rho_{2 \cdot 3^k}^\sigma)$,
  and the mean dimension lower bound $\mathrm{mdim}(B, \sigma) \ge 1/4$
  (`quarter_le_meanDim_baseShift`).

## Main declarations

- `Papers.«arxiv-2602.22643».stringE`, `Papers.«arxiv-2602.22643».mem_stringE_iff`,
  `Papers.«arxiv-2602.22643».isClosed_stringE`, `Papers.«arxiv-2602.22643».nonempty_stringE`:
  the two-sided set-valued product string $E \subseteq \mathcal{I}$.
- `Papers.«arxiv-2602.22643».baseOrbit`, `Papers.«arxiv-2602.22643».baseSetB`,
  `Papers.«arxiv-2602.22643».isClosed_baseSetB`, `Papers.«arxiv-2602.22643».isCompact_baseSetB`,
  `Papers.«arxiv-2602.22643».mapsTo_baseShift_baseSetB`,
  `Papers.«arxiv-2602.22643».image_twoSidedShift_baseSetB_eq`:
  shift orbit of $E$, orbit closure $B$, compactness, and shift invariance.
- `Papers.«arxiv-2602.22643».exists_negOne_run_of_mem_baseSetB`,
  `Papers.«arxiv-2602.22643».allNegOne`, `Papers.«arxiv-2602.22643».allNegOne_mem_baseSetB`,
  `Papers.«arxiv-2602.22643».BaseSubshift`, `Papers.«arxiv-2602.22643».baseAllNegOne`,
  `Papers.«arxiv-2602.22643».baseShift`, `Papers.«arxiv-2602.22643».baseShift_eq_self_iff`,
  `Papers.«arxiv-2602.22643».exists_baseSubshift_tail_negOne`:
  uniform $(-1)$-run transfer, base subshift $(B, \sigma)$, fixed-point uniqueness, and tail
  witness.
- `Papers.«arxiv-2602.22643».baseDist`,
  `Papers.«arxiv-2602.22643».isCompatibleMetric_baseDist`,
  `Papers.«arxiv-2602.22643».widimWith_dynDist_baseShift_ge`,
  `Papers.«arxiv-2602.22643».quarter_le_meanWidimWith_baseShift`,
  `Papers.«arxiv-2602.22643».quarter_le_meanDim_baseShift`:
  dyadic shift metric on $B$ and Gromov mean dimension lower bound $\mathrm{mdim}(B, \sigma) \ge
  1/4$.

## Source correspondence

Corresponds to Section 6.1 ("The base $(B, \sigma)$", definition of $E$,
$B = \overline{\sigma(E)}$, and fixed-point uniqueness $\{-1\}^\mathbb{Z}$) and Section 6.2
(lower bound $\mathrm{mdim}(B, \sigma) \ge 1/4$) of `arXiv:2602.22643v1`.

-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_22643

/-! ### 1. The String $E$, Shift Orbit, and Base Subshift Set $B$ -/

section StringAndBaseSet

/-- The two-sided string $E = \prod_{i \in \mathbb{Z}} F_i \subseteq I^\mathbb{Z}$. -/
def stringE : Set FullShiftSpace :=
  {x : FullShiftSpace | ∀ i : ℤ, x i ∈ letterSet (letterAt i)}

/-- Definitional formula for `stringE`. -/
theorem stringE_def :
    stringE = {x : FullShiftSpace | ∀ i : ℤ, x i ∈ letterSet (letterAt i)} := by rfl

/-- Membership characterization for `stringE`. -/
@[simp, grind =]
theorem mem_stringE_iff {x : FullShiftSpace} :
    x ∈ stringE ↔ ∀ i : ℤ, x i ∈ letterSet (letterAt i) := by rfl

/-- `stringE` is closed in `FullShiftSpace`. -/
theorem isClosed_stringE : IsClosed stringE := by
  have heq : stringE = ⋂ i : ℤ, (fun x : FullShiftSpace ↦ x i) ⁻¹' letterSet (letterAt i) := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ (isClosed_letterSet (letterAt i)).preimage (continuous_apply i)

/-- `stringE` is compact in `FullShiftSpace`. -/
theorem isCompact_stringE : IsCompact stringE :=
  isClosed_stringE.isCompact

/-- `stringE` is nonempty. -/
theorem nonempty_stringE : stringE.Nonempty := by
  refine ⟨fun i ↦ if letterAt i then ofUnitInterval 0 else negOneLetter, fun i ↦ ?_⟩
  cases h : letterAt i
  · simp [h]
  · exact ⟨0, by simp [h]⟩

/-- The $\mathbb{Z}$-shift orbit $\bigcup_{k \in \mathbb{Z}} \sigma^k(E)$ of `stringE` in
`FullShiftSpace`. -/
def baseOrbit : Set FullShiftSpace :=
  ⋃ k : ℤ, ((⇑(Dynamics.twoSidedShift Alphabet ^ k)) '' stringE)

/-- Definitional formula for `baseOrbit`. -/
theorem baseOrbit_def :
    baseOrbit = ⋃ k : ℤ, ((⇑(Dynamics.twoSidedShift Alphabet ^ k)) '' stringE) := by rfl

/-- Membership characterization for `baseOrbit`. -/
@[simp, grind =]
theorem mem_baseOrbit_iff {q : FullShiftSpace} :
    q ∈ baseOrbit ↔ ∃ k : ℤ, ∃ x ∈ stringE, (Dynamics.twoSidedShift Alphabet ^ k) x = q := by
  simp [baseOrbit]

/-- `stringE` is contained in `baseOrbit` (via the $0$-shift). -/
theorem stringE_subset_baseOrbit : stringE ⊆ baseOrbit := fun x hx ↦
  mem_baseOrbit_iff.mpr ⟨0, x, hx, by simp⟩

/-- `baseOrbit` is nonempty. -/
theorem nonempty_baseOrbit : baseOrbit.Nonempty :=
  let ⟨x, hx⟩ := nonempty_stringE
  ⟨x, stringE_subset_baseOrbit hx⟩

/-- Every integer power of `Dynamics.twoSidedShift Alphabet` maps `baseOrbit` into `baseOrbit`. -/
theorem mapsTo_twoSidedShift_zpow_baseOrbit (m : ℤ) :
    MapsTo ⇑(Dynamics.twoSidedShift Alphabet ^ m) baseOrbit baseOrbit := by
  intro q hq
  obtain ⟨k, x, hx, rfl⟩ := mem_baseOrbit_iff.mp hq
  refine mem_baseOrbit_iff.mpr ⟨m + k, x, hx, ?_⟩
  exact Dynamics.homeomorph_zpow_add_apply (Dynamics.twoSidedShift Alphabet) m k x

/-- Every integer power of `Dynamics.twoSidedShift Alphabet` leaves `baseOrbit` setwise
invariant. -/
theorem image_twoSidedShift_zpow_baseOrbit_eq (m : ℤ) :
    ⇑(Dynamics.twoSidedShift Alphabet ^ m) '' baseOrbit = baseOrbit := by
  refine Subset.antisymm (mapsTo_twoSidedShift_zpow_baseOrbit m).image_subset fun q hq ↦ ?_
  refine ⟨(Dynamics.twoSidedShift Alphabet ^ (-m)) q,
    mapsTo_twoSidedShift_zpow_baseOrbit (-m) hq, ?_⟩
  rw [← Dynamics.homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]

/-- The base subshift carrier $B = \overline{\bigcup_{k \in \mathbb{Z}} \sigma^k(E)} \subseteq
\mathcal{I}$. -/
def baseSetB : Set FullShiftSpace :=
  closure baseOrbit

/-- Definitional formula for `baseSetB`. -/
theorem baseSetB_def : baseSetB = closure baseOrbit := by rfl

/-- `baseSetB` is closed in `FullShiftSpace`. -/
theorem isClosed_baseSetB : IsClosed baseSetB :=
  isClosed_closure

/-- `baseSetB` is compact in `FullShiftSpace`. -/
theorem isCompact_baseSetB : IsCompact baseSetB :=
  isClosed_baseSetB.isCompact

/-- `baseOrbit` is contained in `baseSetB`. -/
theorem baseOrbit_subset_baseSetB : baseOrbit ⊆ baseSetB :=
  subset_closure

/-- `stringE` is contained in `baseSetB`. -/
theorem stringE_subset_baseSetB : stringE ⊆ baseSetB :=
  stringE_subset_baseOrbit.trans baseOrbit_subset_baseSetB

/-- Every point of `stringE` belongs to `baseSetB`. -/
theorem mem_baseSetB_of_mem_stringE {x : FullShiftSpace} (hx : x ∈ stringE) : x ∈ baseSetB :=
  stringE_subset_baseSetB hx

/-- `baseSetB` is nonempty. -/
theorem nonempty_baseSetB : baseSetB.Nonempty :=
  nonempty_baseOrbit.mono baseOrbit_subset_baseSetB

/-- Every integer power of `Dynamics.twoSidedShift Alphabet` leaves `baseSetB` setwise
invariant. -/
theorem image_twoSidedShift_zpow_baseSetB_eq (m : ℤ) :
    ⇑(Dynamics.twoSidedShift Alphabet ^ m) '' baseSetB = baseSetB := by
  rw [baseSetB_def, (Dynamics.twoSidedShift Alphabet ^ m).image_closure baseOrbit,
    image_twoSidedShift_zpow_baseOrbit_eq m]

/-- `Dynamics.twoSidedShift Alphabet '' baseSetB = baseSetB`. -/
theorem image_twoSidedShift_baseSetB_eq :
    ⇑(Dynamics.twoSidedShift Alphabet) '' baseSetB = baseSetB := by
  simpa using image_twoSidedShift_zpow_baseSetB_eq 1

/-- `Dynamics.twoSidedShift Alphabet` maps `baseSetB` into `baseSetB`. -/
theorem mapsTo_baseShift_baseSetB :
    MapsTo ⇑(Dynamics.twoSidedShift Alphabet) baseSetB baseSetB := fun _ hq ↦
  image_twoSidedShift_baseSetB_eq ▸ mem_image_of_mem _ hq

/-- `(Dynamics.twoSidedShift Alphabet).symm` maps `baseSetB` into `baseSetB`. -/
theorem mapsTo_twoSidedShift_symm_baseSetB :
    MapsTo ⇑(Dynamics.twoSidedShift Alphabet).symm baseSetB baseSetB := by
  intro q hq
  have hsymm : (Dynamics.twoSidedShift Alphabet).symm q =
      (Dynamics.twoSidedShift Alphabet ^ (-1 : ℤ)) q := by
    rw [zpow_neg_one]; rfl
  rw [hsymm, ← image_twoSidedShift_zpow_baseSetB_eq (-1)]
  exact mem_image_of_mem _ hq

/-- Every integer power of `Dynamics.twoSidedShift Alphabet` maps `baseSetB` into `baseSetB`. -/
theorem mapsTo_twoSidedShift_zpow_baseSetB (m : ℤ) :
    MapsTo ⇑(Dynamics.twoSidedShift Alphabet ^ m) baseSetB baseSetB := fun _ hq ↦
  image_twoSidedShift_zpow_baseSetB_eq m ▸ mem_image_of_mem _ hq

end StringAndBaseSet

/-! ### 2. Uniform $(-1)$-Run Transfer, $\{-1\}^\mathbb{Z}$, and Subshift $(B, \sigma)$ -/

section BaseSubshiftAndFixedPoint

/-- **Uniform $(-1)$-run transfer**: every $q \in B$ inherits from $E$ the uniform run property
that on every interval $[j, j + 4 \cdot 3^n]$, there exist $2n + 1$ consecutive indices at which
$q$ equals `negOneLetter`. -/
theorem exists_negOne_run_of_mem_baseSetB {q : FullShiftSpace} (hq : q ∈ baseSetB)
    (j : ℤ) (n : ℕ) :
    ∃ s : ℤ, j ≤ s ∧ s + (2 * n + 1 : ℤ) ≤ j + 4 * 3 ^ n + 1 ∧
      ∀ l : ℕ, l < 2 * n + 1 → q (s + l) = negOneLetter := by
  let I : Finset ℤ :=
    (Finset.Icc j (j + 4 * 3 ^ n + 1)).filter fun s ↦ s + (2 * n + 1 : ℤ) ≤ j + 4 * 3 ^ n + 1
  let S : Set FullShiftSpace :=
    ⋃ s ∈ I, ⋂ l ∈ Finset.range (2 * n + 1), {x : FullShiftSpace | x (s + l) = negOneLetter}
  have hS_closed : IsClosed S :=
    I.finite_toSet.isClosed_biUnion fun s _ ↦ isClosed_biInter fun l _ ↦
      isClosed_singleton.preimage (continuous_apply (s + l))
  have hsub : baseOrbit ⊆ S := by
    intro y hy
    obtain ⟨k, x, hx, rfl⟩ := mem_baseOrbit_iff.mp hy
    obtain ⟨s', hs1, hs2, hs_false⟩ := exists_false_run_letterAt (j + k) n
    let s : ℤ := s' - k
    have hs_mem : s ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp [s]; omega⟩
    refine mem_iUnion₂.mpr ⟨s, hs_mem, mem_iInter₂.mpr fun l hl ↦ ?_⟩
    change ((Dynamics.twoSidedShift Alphabet ^ k) x) (s + l) = negOneLetter
    rw [Dynamics.twoSidedShift_zpow_apply,
      show s + (l : ℤ) + k = s' + (l : ℤ) by dsimp [s]; omega]
    have hmem := mem_stringE_iff.mp hx (s' + l)
    rw [hs_false l (Finset.mem_range.mp hl), letterSet_false, mem_singleton_iff] at hmem
    exact hmem
  have hqS : q ∈ S := closure_minimal hsub hS_closed hq
  obtain ⟨s, hsI, hs_run⟩ := mem_iUnion₂.mp hqS
  rw [Finset.mem_filter, Finset.mem_Icc] at hsI
  refine ⟨s, hsI.1.1, hsI.2, fun l hl ↦ ?_⟩
  exact mem_iInter₂.mp hs_run l (Finset.mem_range.mpr hl)

/-- The constant $-1$ sequence $\{-1\}^\mathbb{Z} \in \mathcal{I}$. -/
def allNegOne : FullShiftSpace :=
  fun _ ↦ negOneLetter

/-- Definitional formula for `allNegOne`. -/
theorem allNegOne_def : allNegOne = fun _ ↦ negOneLetter := by rfl

/-- Coordinatewise evaluation of `allNegOne`. -/
@[simp, grind =]
theorem allNegOne_apply (i : ℤ) : allNegOne i = negOneLetter := by rfl

/-- The constant $-1$ sequence $\{-1\}^\mathbb{Z}$ belongs to $B = \overline{\sigma(E)}$. -/
theorem allNegOne_mem_baseSetB : allNegOne ∈ baseSetB := by
  rw [baseSetB_def, mem_closure_iff]
  intro U hU_open hU_mem
  rw [isOpen_pi_iff] at hU_open
  obtain ⟨J, V, hV, hJ_sub⟩ := hU_open allNegOne hU_mem
  let m : ℕ := J.sup Int.natAbs
  obtain ⟨s, _, _, hs_false⟩ := exists_false_run_aligned_pos m 0
  obtain ⟨x, hx⟩ := nonempty_stringE
  let k : ℤ := s + (m : ℤ)
  let q : FullShiftSpace := (Dynamics.twoSidedShift Alphabet ^ k) x
  refine ⟨q, hJ_sub fun i hiJ ↦ ?_, mem_baseOrbit_iff.mpr ⟨k, x, hx, rfl⟩⟩
  have hi_le : i.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) hiJ
  let l : ℕ := (i + (m : ℤ)).toNat
  have hl_lt : l < 2 * m + 1 := by omega
  have hcoord : i + k = s + (l : ℤ) := by dsimp [k, l]; omega
  have hq_eq : q i = negOneLetter := by
    change ((Dynamics.twoSidedShift Alphabet ^ k) x) i = negOneLetter
    rw [Dynamics.twoSidedShift_zpow_apply, hcoord]
    have hmem := mem_stringE_iff.mp hx (s + l)
    rw [hs_false l hl_lt, letterSet_false, mem_singleton_iff] at hmem
    exact hmem
  rw [hq_eq]
  exact (hV i hiJ).2

/-- The base subshift space $B \subseteq \mathcal{I}$. -/
abbrev BaseSubshift : Type := ↥baseSetB

instance instCompactSpaceBaseSubshift : CompactSpace BaseSubshift :=
  isCompact_iff_compactSpace.mp isCompact_baseSetB

instance instNonemptyBaseSubshift : Nonempty BaseSubshift :=
  nonempty_baseSetB.to_subtype

/-- Distance on `Alphabet` inherited from $\mathbb{R}$ is bounded by $2$. -/
theorem dist_alphabet_le_two (a b : Alphabet) : dist a b ≤ 2 := by
  have ha : -1 ≤ a.1 ∧ a.1 ≤ 1 := by
    rcases a.2 with ⟨ha0, ha1⟩ | ha_neg
    · exact ⟨by linarith, ha1⟩
    · rw [mem_singleton_iff] at ha_neg; exact ⟨by linarith, by linarith⟩
  have hb : -1 ≤ b.1 ∧ b.1 ≤ 1 := by
    rcases b.2 with ⟨hb0, hb1⟩ | hb_neg
    · exact ⟨by linarith, hb1⟩
    · rw [mem_singleton_iff] at hb_neg; exact ⟨by linarith, by linarith⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The dyadic shift metric `dyadicShiftDist dist` is compatible with the product topology on
`FullShiftSpace`. -/
theorem isCompatibleMetric_fullShiftSpace :
    TopologicalSpace.IsCompatibleMetric (dyadicShiftDist (dist : Alphabet → Alphabet → ℝ)) :=
  isCompatibleMetric_dyadicShiftDist TopologicalSpace.isCompatibleMetric_dist
    (by norm_num) dist_alphabet_le_two

/-- Canonical compatible metric on `BaseSubshift` obtained by restricting
`dyadicShiftDist dist`. -/
noncomputable def baseDist (q q' : BaseSubshift) : ℝ :=
  dyadicShiftDist (dist : Alphabet → Alphabet → ℝ) q.1 q'.1

/-- Definitional formula for `baseDist`. -/
theorem baseDist_def :
    baseDist = fun q q' : BaseSubshift ↦
      dyadicShiftDist (dist : Alphabet → Alphabet → ℝ) q.1 q'.1 := by rfl

/-- Pointwise formula for `baseDist`. -/
@[simp, grind =]
theorem baseDist_apply (q q' : BaseSubshift) :
    baseDist q q' = dyadicShiftDist (dist : Alphabet → Alphabet → ℝ) q.1 q'.1 := by rfl

/-- `baseDist` is a topology-compatible metric on `BaseSubshift`. -/
theorem isCompatibleMetric_baseDist : TopologicalSpace.IsCompatibleMetric baseDist :=
  isCompatibleMetric_fullShiftSpace.comap Topology.IsEmbedding.subtypeVal

instance instMetrizableSpaceBaseSubshift : TopologicalSpace.MetrizableSpace BaseSubshift :=
  isCompatibleMetric_baseDist.metrizableSpace

/-- The unique shift-fixed point $\{-1\}^\mathbb{Z}$ viewed in `BaseSubshift`. -/
def baseAllNegOne : BaseSubshift :=
  ⟨allNegOne, allNegOne_mem_baseSetB⟩

/-- Underlying sequence of `baseAllNegOne`. -/
@[simp, grind =]
theorem coe_baseAllNegOne : (baseAllNegOne : FullShiftSpace) = allNegOne := by rfl

/-- Coordinatewise evaluation of `baseAllNegOne`. -/
theorem coe_baseAllNegOne_apply (i : ℤ) :
    (baseAllNegOne : FullShiftSpace) i = negOneLetter := by rfl

/-- Restriction of the two-sided shift homeomorphism $\sigma$ to `BaseSubshift`. -/
def baseShift : BaseSubshift ≃ₜ BaseSubshift where
  toFun q := ⟨Dynamics.twoSidedShift Alphabet q.1, mapsTo_baseShift_baseSetB q.2⟩
  invFun q :=
    ⟨(Dynamics.twoSidedShift Alphabet).symm q.1, mapsTo_twoSidedShift_symm_baseSetB q.2⟩
  left_inv q := Subtype.ext ((Dynamics.twoSidedShift Alphabet).left_inv q.1)
  right_inv q := Subtype.ext ((Dynamics.twoSidedShift Alphabet).right_inv q.1)
  continuous_toFun :=
    ((Dynamics.twoSidedShift Alphabet).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Dynamics.twoSidedShift Alphabet).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying sequence of `baseShift q`. -/
@[simp, grind =]
theorem coe_baseShift (q : BaseSubshift) :
    (baseShift q : FullShiftSpace) = Dynamics.twoSidedShift Alphabet q.1 := by rfl

/-- Coordinatewise evaluation of `baseShift q`. -/
theorem baseShift_apply (q : BaseSubshift) (i : ℤ) :
    (baseShift q : FullShiftSpace) i = q.1 (i + 1) := by rfl

/-- Underlying sequence of `baseShift.symm q`. -/
@[simp, grind =]
theorem coe_baseShift_symm (q : BaseSubshift) :
    (baseShift.symm q : FullShiftSpace) = (Dynamics.twoSidedShift Alphabet).symm q.1 := by rfl

/-- Coordinatewise evaluation of `baseShift.symm q`. -/
theorem baseShift_symm_apply (q : BaseSubshift) (i : ℤ) :
    (baseShift.symm q : FullShiftSpace) i = q.1 (i - 1) := by rfl

/-- Underlying sequence of `(⇑baseShift)^[n] q`. -/
@[simp]
theorem coe_baseShift_iterate (n : ℕ) (q : BaseSubshift) :
    ((⇑baseShift)^[n] q : FullShiftSpace) = (⇑(Dynamics.twoSidedShift Alphabet))^[n] q.1 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Coordinatewise evaluation of `(⇑baseShift)^[n] q`. -/
theorem baseShift_iterate_apply (n : ℕ) (q : BaseSubshift) (i : ℤ) :
    ((⇑baseShift)^[n] q : FullShiftSpace) i = q.1 (i + n) := by
  rw [coe_baseShift_iterate, Dynamics.twoSidedShift_iterate_apply]

/-- Underlying sequence of `(baseShift ^ n) q` for $n \in \mathbb{Z}$. -/
@[simp]
theorem coe_baseShift_zpow (n : ℤ) (q : BaseSubshift) :
    ((baseShift ^ n) q : FullShiftSpace) = (Dynamics.twoSidedShift Alphabet ^ n) q.1 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Dynamics.homeomorph_zpow_natCast_eq_iterate,
      Dynamics.homeomorph_zpow_natCast_eq_iterate, coe_baseShift_iterate]
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← Dynamics.homeomorph_symm_zpow_apply, ← Dynamics.homeomorph_symm_zpow_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate]
    induction m + 1 generalizing q with
    | zero => rfl
    | succ r ih => simp [Function.iterate_succ_apply', ih]

/-- Coordinatewise evaluation of `(baseShift ^ n) q` for $n \in \mathbb{Z}$. -/
theorem baseShift_zpow_apply (n : ℤ) (q : BaseSubshift) (i : ℤ) :
    ((baseShift ^ n) q : FullShiftSpace) i = q.1 (i + n) := by
  rw [coe_baseShift_zpow, Dynamics.twoSidedShift_zpow_apply]

/-- Underlying sequence of `(baseShift ^ n) q` for $n \in \mathbb{N}$. -/
theorem coe_baseShift_pow (n : ℕ) (q : BaseSubshift) :
    ((baseShift ^ n) q : FullShiftSpace) = (Dynamics.twoSidedShift Alphabet ^ n) q.1 := by
  simpa using coe_baseShift_zpow (n : ℤ) q

/-- Coordinatewise evaluation of `(baseShift ^ n) q` for $n \in \mathbb{N}$. -/
theorem baseShift_pow_apply (n : ℕ) (q : BaseSubshift) (i : ℤ) :
    ((baseShift ^ n) q : FullShiftSpace) i = q.1 (i + n) := by
  simpa using baseShift_zpow_apply (n : ℤ) q i

/-- **Unique fixed point of $(B, \sigma)$**: `baseShift q = q ↔ q = baseAllNegOne`. -/
@[simp]
theorem baseShift_eq_self_iff {q : BaseSubshift} : baseShift q = q ↔ q = baseAllNegOne := by
  refine ⟨fun hq ↦ Subtype.ext <| funext fun k ↦ ?_, fun hq ↦ ?_⟩
  · have hcoord : ∀ m : ℤ, q.1 m = q.1 0 := fun m ↦ by
      have hfix := Dynamics.homeomorph_zpow_fixed_of_fixed hq m
      have h0 := congrFun (congrArg Subtype.val hfix) 0
      simpa [baseShift_zpow_apply] using h0
    obtain ⟨s, _, _, hs⟩ := exists_negOne_run_of_mem_baseSetB q.2 0 0
    have hs0 : q.1 s = negOneLetter := by simpa using hs 0 (by decide)
    rw [hcoord k, ← hcoord s, hs0, coe_baseAllNegOne_apply]
  · subst hq
    exact Subtype.ext (funext fun _ ↦ rfl)

/-- There exists a non-fixed point $q \in B \setminus \{\{-1\}^\mathbb{Z}\}$ whose nonnegative
coordinates are all `-1`. -/
theorem exists_baseSubshift_tail_negOne :
    ∃ q : BaseSubshift,
      q ≠ baseAllNegOne ∧ ∀ i : ℕ, (q : FullShiftSpace) (i : ℤ) = negOneLetter := by
  classical
  let x₀ : FullShiftSpace := fun i ↦ if letterAt i then ofUnitInterval 0 else negOneLetter
  have hx₀ : x₀ ∈ stringE := fun i ↦ by
    cases h : letterAt i
    · simp [x₀, h]
    · exact ⟨0, by simp [x₀, h]⟩
  have hstep : ∀ k : ℕ, ∃ p : ℕ, p + (2 * (k + 1) + 1) + 1 ≤ 2 * 3 ^ (k + 1) ∧
      letterAt ((p + 1 : ℕ) : ℤ) = true ∧
      ∀ l : ℕ, l < 2 * (k + 1) + 1 → letterAt ((p + 1 + l + 1 : ℕ) : ℤ) = false := by
    intro k
    have hex := hasFalseRun_wordH (k + 1)
    let s : ℕ := Nat.find hex
    obtain ⟨_, hs_len, hs_false⟩ := Nat.find_spec hex
    rcases wordH_endpoints_and_noAdjTrue (k + 1) with ⟨_, h1, _, _⟩
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : Nat.find hex = 0 := Nat.eq_zero_of_not_pos h0
      have hf1 := hs_false 1 (by omega)
      rw [hs0, zero_add, h1] at hf1
      cases hf1
    let p : ℕ := s - 1
    have hp_not : ¬ (p ≤ (wordH (k + 1)).length ∧
        HasFalseRunAt (wordH (k + 1)) (2 * (k + 1) + 1) p) := Nat.find_min hex (by omega)
    have hp_lt_len : p < (wordH (k + 1)).length := by omega
    have hp_ne_false : (wordH (k + 1))[p]? ≠ some false := fun hpf ↦ by
      apply hp_not
      refine ⟨by omega, by omega, fun l hl ↦ ?_⟩
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · simpa using hpf
      · rw [show p + l = s + (l - 1) by omega]
        exact hs_false (l - 1) (by omega)
    have hp_true : (wordH (k + 1))[p]? = some true := by
      rw [List.getElem?_eq_getElem hp_lt_len] at hp_ne_false ⊢
      cases hval : (wordH (k + 1))[p]
      · exact False.elim (hp_ne_false (by simp [hval]))
      · simp
    have hlen_w : (wordH (k + 1)).length = 2 * 3 ^ (k + 1) := length_wordH (k + 1)
    have hp_lt : p < 2 * 3 ^ (k + 1) := hlen_w ▸ hp_lt_len
    refine ⟨p, by omega, ?_, fun l hl ↦ ?_⟩
    · have hlat := letterAtPos_succ_eq_wordH (k := k + 1) (j := p) hp_lt
      rw [hp_true] at hlat
      rw [letterAt_natCast_pos (Nat.succ_pos p)]
      exact Option.some.inj hlat
    · have hs_eq : p + 1 + l = s + l := by omega
      have hidx_lt : s + l < 2 * 3 ^ (k + 1) := by omega
      have hlat := letterAtPos_succ_eq_wordH (k := k + 1) (j := s + l) hidx_lt
      rw [hs_false l hl] at hlat
      rw [hs_eq, letterAt_natCast_pos (Nat.succ_pos _)]
      exact Option.some.inj hlat
  choose p hp_bound hp_true hp_false using hstep
  let qSeq : ℕ → BaseSubshift := fun k ↦
    (baseShift ^ ((p k + 2 : ℕ) : ℤ)) ⟨x₀, mem_baseSetB_of_mem_stringE hx₀⟩
  obtain ⟨q, -, hcl⟩ :=
    isCompact_univ.exists_clusterPt (f := Filter.map qSeq Filter.atTop)
      (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hmem_of_closed : ∀ {C : Set BaseSubshift}, IsClosed C → (∀ᶠ k in atTop, qSeq k ∈ C) →
      q ∈ C := fun {C} hC hev ↦ by
    by_contra hqC
    have hbot : ∅ ∈ 𝓝 q ⊓ Filter.map qSeq Filter.atTop := by
      rw [← compl_inter_self C]
      exact Filter.inter_mem (Filter.mem_inf_of_left (hC.isOpen_compl.mem_nhds hqC))
        (Filter.mem_inf_of_right (Filter.mem_map.mpr hev))
    exact hcl.neBot.ne (Filter.empty_mem_iff_bot.mp hbot)
  have hneg1 : (q : FullShiftSpace) (-1) = ofUnitInterval 0 := by
    let C₀ : Set BaseSubshift := {z : BaseSubshift | (z : FullShiftSpace) (-1) = ofUnitInterval 0}
    refine hmem_of_closed (C := C₀) (isClosed_singleton.preimage
      ((continuous_apply (-1)).comp continuous_subtype_val)) (Eventually.of_forall fun k ↦ ?_)
    change ((qSeq k : FullShiftSpace) (-1)) = ofUnitInterval 0
    rw [baseShift_zpow_apply, show (-1 : ℤ) + ((p k + 2 : ℕ) : ℤ) = ((p k + 1 : ℕ) : ℤ) by omega]
    have hpt := hp_true k
    dsimp only [x₀]
    rw [hpt]
    simp
  have htail : ∀ i : ℕ, (q : FullShiftSpace) (i : ℤ) = negOneLetter := fun i ↦ by
    let Cᵢ : Set BaseSubshift := {z : BaseSubshift | (z : FullShiftSpace) (i : ℤ) = negOneLetter}
    refine hmem_of_closed (C := Cᵢ) (isClosed_singleton.preimage
      ((continuous_apply (i : ℤ)).comp continuous_subtype_val))
      (eventually_atTop.mpr ⟨i, fun k hk ↦ ?_⟩)
    change ((qSeq k : FullShiftSpace) (i : ℤ)) = negOneLetter
    rw [baseShift_zpow_apply,
      show (i : ℤ) + ((p k + 2 : ℕ) : ℤ) = ((p k + 1 + i + 1 : ℕ) : ℤ) by omega]
    have hpf := hp_false k i (by omega)
    dsimp only [x₀]
    rw [hpf]
    simp
  refine ⟨q, fun hq_eq ↦ ?_, htail⟩
  have hval := congrArg Subtype.val (congrFun (congrArg Subtype.val hq_eq) (-1))
  rw [hneg1, coe_baseAllNegOne_apply, coe_ofUnitInterval, coe_negOneLetter] at hval
  norm_num at hval

end BaseSubshiftAndFixedPoint

/-! ### 3. Section 6.2: Mean Dimension Lower Bound $\mathrm{mdim}(B, \sigma) \ge 1/4$ -/

section MeanDimLowerBound

/-- The `0`-th coordinate distance on `FullShiftSpace` is bounded above by `dyadicShiftDist dist`.
-/
theorem dist_apply_zero_le_dyadicShiftDist (x x' : FullShiftSpace) :
    dist (x 0) (x' 0) ≤ dyadicShiftDist (dist : Alphabet → Alphabet → ℝ) x x' := by
  let w : ℕ → ℝ := fun k ↦
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega))
      fun i ↦ dist (x i) (x' i)
  let term : ℕ → ℝ := fun k ↦ w k / (2 : ℝ) ^ k
  have hnn : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    div_nonneg ((dist_nonneg : 0 ≤ dist (x 0) (x' 0)).trans
      (Finset.le_sup' (fun i ↦ dist (x i) (x' i)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
      (by positivity)
  have hle : ∀ k : ℕ, term k ≤ 2 / (2 : ℝ) ^ k := fun k ↦
    div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun i _ ↦ dist_alphabet_le_two _ _)
      (by positivity)
  have hsum_maj : Summable (fun k : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ k) := by
    simpa [div_eq_mul_inv] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (2 : ℝ)
  have hsum : Summable term := Summable.of_nonneg_of_le hnn hle hsum_maj
  have h0 : term 0 = dist (x 0) (x' 0) := by simp [term, w]
  rw [dyadicShiftDist_def]
  exact h0 ▸ hsum.le_tsum 0 fun k _ ↦ hnn k

private lemma count_true_ofFn :
    ∀ {n : ℕ} (f : Fin n → Bool),
      (List.ofFn f).count true = (Finset.univ.filter fun j : Fin n ↦ f j = true).card
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.count_cons, count_true_ofFn]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    cases f 0 <;> simp [add_comm]

private lemma wordH_eq_ofFn (k : ℕ) :
    wordH k = List.ofFn fun j : Fin (2 * 3 ^ k) ↦ letterAt ((j.1 : ℤ) + 1) := by
  refine List.ext_getElem (by rw [length_wordH, List.length_ofFn]) fun i hi1 _ ↦ ?_
  rw [List.getElem_ofFn]
  have hi_lt : i < 2 * 3 ^ k := by simpa [length_wordH] using hi1
  have hlat := letterAtPos_succ_eq_wordH (k := k) (j := i) hi_lt
  rw [List.getElem?_eq_getElem hi1] at hlat
  rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by omega, letterAt_natCast_pos (Nat.succ_pos i)]
  exact (Option.some.inj hlat).symm

/-- For every $k \in \mathbb{N}$ and $0 < \varepsilon < 1$, the Gromov width dimension of
`BaseSubshift` at length $2 \cdot 3^k$ satisfies
$p_{k+1} = (3^k + 1) / 2 \le \mathrm{widim}_\varepsilon(B, d^\sigma_{2 \cdot 3^k})$. -/
theorem widimWith_dynDist_baseShift_ge (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (((3 ^ k + 1) / 2 : ℕ) : ℕ∞) ≤
      Dynamics.widimWith (Dynamics.dynDist (⇑baseShift) baseDist (2 * 3 ^ k)) ε := by
  let L : ℕ := 2 * 3 ^ k
  let p : ℕ := (3 ^ k + 1) / 2
  let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L ↦ letterAt ((j.1 : ℤ) + 1) = true
  have hS_card : S.card = p := by
    change (Finset.univ.filter fun j : Fin (2 * 3 ^ k) ↦ letterAt ((j.1 : ℤ) + 1) = true).card =
      (3 ^ k + 1) / 2
    rw [← count_true_ofFn, ← wordH_eq_ofFn, count_true_wordH]
  let e : S ≃ Fin p := Fintype.equivFinOfCardEq (by simp [hS_card])
  let y : (Fin p → unitInterval) → FullShiftSpace := fun u i ↦
    if hi : 0 < i ∧ i ≤ (L : ℤ) ∧ letterAt i = true then
      let j : Fin L := ⟨(i - 1).toNat, by omega⟩
      have hji : ((j.1 : ℤ) + 1) = i := by dsimp [j]; omega
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji.symm ▸ hi.2.2⟩
      ofUnitInterval (u (e ⟨j, hj⟩))
    else if letterAt i = true then
      ofUnitInterval 0
    else
      negOneLetter
  have hy_mem : ∀ u, y u ∈ stringE := fun u i ↦ by
    dsimp only [y]
    split_ifs with hi ht
    · simp only [hi.2.2, letterSet_true]; exact ⟨_, rfl⟩
    · simp only [ht, letterSet_true]; exact ⟨0, rfl⟩
    · rw [Bool.eq_false_iff.mpr ht, letterSet_false, mem_singleton_iff]
  let ι : (Fin p → unitInterval) → BaseSubshift := fun u ↦
    ⟨Dynamics.twoSidedShift Alphabet (y u),
      mapsTo_baseShift_baseSetB (mem_baseSetB_of_mem_stringE (hy_mem u))⟩
  have hι_cont : Continuous ι := by
    refine Continuous.subtype_mk
      ((Dynamics.twoSidedShift Alphabet).continuous.comp (continuous_pi fun i ↦ ?_)) _
    by_cases hi : 0 < i ∧ i ≤ (L : ℤ) ∧ letterAt i = true
    · let j : Fin L := ⟨(i - 1).toNat, by omega⟩
      have hji : ((j.1 : ℤ) + 1) = i := by dsimp [j]; omega
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji.symm ▸ hi.2.2⟩
      refine (continuous_ofUnitInterval.comp (continuous_apply (e ⟨j, hj⟩))).congr fun u ↦ ?_
      dsimp only [y]; rw [dite_eq_left hi]
      rfl
    · by_cases ht : letterAt i = true
      · refine (continuous_const (y := ofUnitInterval 0)).congr fun u ↦ ?_
        dsimp only [y]; rw [dite_eq_right hi, ite_eq_left ht]
      · refine (continuous_const (y := negOneLetter)).congr fun u ↦ ?_
        dsimp only [y]; rw [dite_eq_right hi, ite_eq_right ht]
  have hL_pos : 0 < L := by positivity
  have hι_dist : ∀ u u' : Fin p → unitInterval,
      dist u u' ≤ Dynamics.dynDist (⇑baseShift) baseDist L (ι u) (ι u') := by
    intro u u'
    have hdyn_nn : 0 ≤ Dynamics.dynDist (⇑baseShift) baseDist L (ι u) (ι u') :=
      (isCompatibleMetric_baseDist.nonneg (ι u) (ι u')).trans
        (by simpa using Dynamics.le_dynDist_of_lt (⇑baseShift) baseDist hL_pos (ι u) (ι u'))
    refine (dist_pi_le_iff hdyn_nn).mpr fun idx ↦ ?_
    let j : Fin L := (e.symm idx).1
    have hj : j ∈ S := (e.symm idx).2
    have hej : e ⟨j, hj⟩ = idx := by simpa only [Subtype.coe_eta] using e.apply_symm_apply idx
    have hj_true : letterAt ((j.1 : ℤ) + 1) = true := (Finset.mem_filter.mp hj).2
    have hι_eval : ∀ w : Fin p → unitInterval,
        (ι w : FullShiftSpace) (j.1 : ℤ) = ofUnitInterval (w idx) := fun w ↦ by
      have hi : 0 < (j.1 : ℤ) + 1 ∧ (j.1 : ℤ) + 1 ≤ (L : ℤ) ∧
          letterAt ((j.1 : ℤ) + 1) = true := ⟨by omega, by have := j.2; omega, hj_true⟩
      change y w ((j.1 : ℤ) + 1) = ofUnitInterval (w idx)
      dsimp only [y]
      rw [dite_eq_left hi]
      congr 1
      have hj_eq : (⟨((j.1 : ℤ) + 1 - 1).toNat, by have := j.2; omega⟩ : Fin L) = j :=
        Fin.ext (by dsimp only; omega)
      simp_rw [hj_eq]
      exact congrArg w hej
    calc dist (u idx) (u' idx)
        = dist (ofUnitInterval (u idx)) (ofUnitInterval (u' idx)) :=
          (isometry_ofUnitInterval.dist_eq _ _).symm
      _ = dist ((ι u : FullShiftSpace) (j.1 : ℤ)) ((ι u' : FullShiftSpace) (j.1 : ℤ)) := by
          rw [hι_eval u, hι_eval u']
      _ = dist (((⇑baseShift)^[j.1] (ι u) : FullShiftSpace) 0)
            (((⇑baseShift)^[j.1] (ι u') : FullShiftSpace) 0) := by
          rw [baseShift_iterate_apply, baseShift_iterate_apply, zero_add]
      _ ≤ baseDist ((⇑baseShift)^[j.1] (ι u)) ((⇑baseShift)^[j.1] (ι u')) :=
          dist_apply_zero_le_dyadicShiftDist _ _
      _ ≤ Dynamics.dynDist (⇑baseShift) baseDist L (ι u) (ι u') :=
          Dynamics.le_dynDist_of_lt (⇑baseShift) baseDist j.2 (ι u) (ι u')
  rw [← Metric.widim_pi_Icc_const hε hε1 p]
  exact Dynamics.widimWith_le_of_distanceIncreasing hι_cont hι_dist

/-- Scale-$\varepsilon$ mean width dimension lower bound
$\frac{1}{4} \le \mathrm{meanWidimWith}(\sigma, \mathrm{baseDist}, \varepsilon)$ for all
$0 < \varepsilon < 1$. -/
theorem quarter_le_meanWidimWith_baseShift {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (1 / 4 : ℝ≥0∞) ≤ Dynamics.meanWidimWith (⇑baseShift) baseDist ε := by
  let b : ℕ → ℕ := fun k ↦ 2 * 3 ^ k
  have hb : Tendsto b atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by
    calc N ≤ k := hk
      _ ≤ 3 ^ k := (Nat.lt_pow_self (by decide : 1 < 3)).le
      _ ≤ 2 * 3 ^ k := by omega⟩
  refine Dynamics.le_meanWidimWith_of_subseq isCompatibleMetric_baseDist baseShift.continuous hε
    hb (Eventually.of_forall fun k ↦ ?_)
  have hwid : (((3 ^ k + 1) / 2 : ℕ) : ℝ≥0∞) ≤
      (Dynamics.widimWith (Dynamics.dynDist (⇑baseShift) baseDist (b k)) ε).toENNReal := by
    simpa only [ENat.toENNReal_coe] using
      ENat.toENNReal_mono (widimWith_dynDist_baseShift_ge k hε hε1)
  have h4 : b k ≤ 4 * ((3 ^ k + 1) / 2) := by dsimp [b]; omega
  have h4_real : (b k : ℝ) ≤ 4 * (((3 ^ k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h4
  have hb_pos : (0 : ℝ) < (b k : ℝ) := by dsimp [b]; positivity
  have hreal : (1 / 4 : ℝ) ≤ (((3 ^ k + 1) / 2 : ℕ) : ℝ) / (b k : ℝ) :=
    (le_div_iff₀ hb_pos).mpr (by linarith)
  calc (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((((3 ^ k + 1) / 2 : ℕ) : ℝ) / (b k : ℝ)) := ENNReal.ofReal_le_ofReal hreal
    _ = (((3 ^ k + 1) / 2 : ℕ) : ℝ≥0∞) / (b k : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hb_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ (Dynamics.widimWith (Dynamics.dynDist (⇑baseShift) baseDist (b k)) ε).toENNReal /
          (b k : ℝ≥0∞) := ENNReal.div_le_div_right hwid _

/-- **Section 6.2 lower bound**: $\frac{1}{4} \le \mathrm{mdim}(B, \sigma)$. -/
theorem quarter_le_meanDim_baseShift :
    (1 / 4 : ℝ≥0∞) ≤ Dynamics.meanDim (⇑baseShift) :=
  (quarter_le_meanWidimWith_baseShift (ε := 1 / 2) (by norm_num) (by norm_num)).trans
    (Dynamics.le_meanDim_of_isCompatibleMetric isCompatibleMetric_baseDist (by norm_num))

end MeanDimLowerBound

end Papers.arxiv_2602_22643
