module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "Sidon-type inequalities for
   $p$-adic analogues of Rademacher chaos", arXiv:2604.27181, https://arxiv.org/abs/2604.27181.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SidonChaos.SidonSystem
public import PaperLib.Analysis.Fourier.SidonChaos.VilenkinGroup

import Mathlib.MeasureTheory.Function.Floor

/-!
# Generalized Rademacher Chaos, Paley Enumeration, and Vilenkin $L^\infty$ Bridges

Section 1 definitions, Paley enumeration, and $[0, 1)$-to-`VilenkinGroup p` $L^\infty$ bridges for
A. D. Kazakova, *"Sidon-type inequalities for $p$-adic analogues of Rademacher chaos"*
(`Sidon-property.tex`, lines 53–84): generalized Rademacher
functions `genRademacher`, chaos index sets (`ChaosFreq`, `ChaosDigit`, `ChaosIndex`,
`ChaosFreqBound`, `ChaosIndexBound`, `UnionChaosIndex`), chaos functions (`chaosFunction`,
`singleJChaosFunction`, `unionChaosFunction`), Paley enumeration (`paleyIndex`,
`paleyChaosIndices`, `unionPaleyIndex`), Walsh and Vilenkin $L^\infty$ bridges, and a `p = 3`,
`d = 2` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2604_27181.genRademacher`, `Papers.arxiv_2604_27181.genRademacher_def`,
  `Papers.arxiv_2604_27181.norm_genRademacher`,
  `Papers.arxiv_2604_27181.genRademacher_eq_walshRoot`,
  `Papers.arxiv_2604_27181.genRademacher_eq_walsh`,
  `Papers.arxiv_2604_27181.genRademacher_pow_eq_walsh`,
  `Papers.arxiv_2604_27181.measurable_genRademacher`,
  `Papers.arxiv_2604_27181.aestronglyMeasurable_genRademacher_Ico`.
- `Papers.arxiv_2604_27181.ChaosFreq`, `Papers.arxiv_2604_27181.ChaosDigit`,
  `Papers.arxiv_2604_27181.ChaosIndex`, `Papers.arxiv_2604_27181.ChaosFreqBound`,
  `Papers.arxiv_2604_27181.ChaosIndexBound`, `Papers.arxiv_2604_27181.UnionChaosIndex`,
  `Papers.arxiv_2604_27181.ChaosFreqBound.toChaosFreq`,
  `Papers.arxiv_2604_27181.ChaosIndexBound.toChaosIndex`,
  `Papers.arxiv_2604_27181.ChaosFreq.toChaosIndex`, `Papers.arxiv_2604_27181.ChaosIndex.toUnion`,
  `Papers.arxiv_2604_27181.exists_finset_chaosIndexBound`.
- `Papers.arxiv_2604_27181.chaosFunction`, `Papers.arxiv_2604_27181.singleJChaosFunction`,
  `Papers.arxiv_2604_27181.unionChaosFunction`, `Papers.arxiv_2604_27181.paleyIndex`,
  `Papers.arxiv_2604_27181.paleyChaosIndices`, `Papers.arxiv_2604_27181.unionPaleyIndex`,
  `Papers.arxiv_2604_27181.paleyIndex_injective`,
  `Papers.arxiv_2604_27181.mem_paleyChaosIndices_iff`,
  `Papers.arxiv_2604_27181.paleyChaosIndices_disjoint`,
  `Papers.arxiv_2604_27181.unionPaleyIndex_injective`.
- `Papers.arxiv_2604_27181.chaosFunction_eq_walsh_paleyIndex`,
  `Papers.arxiv_2604_27181.vilenkinChaosChar`, `Papers.arxiv_2604_27181.vilenkinChaosPoly`,
  `Papers.arxiv_2604_27181.vilenkinUnionChaosChar`,
  `Papers.arxiv_2604_27181.vilenkinUnionChaosPoly`,
  `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_sum_eq_vilenkin`,
  `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_sum_eq_ofReal_norm`,
  `Papers.arxiv_2604_27181.eLpNormEssSup_unionChaos_sum_eq_vilenkin`,
  `Papers.arxiv_2604_27181.eLpNormEssSup_unionChaos_sum_eq_ofReal_norm`,
  `Papers.arxiv_2604_27181.eLpNormEssSup_unionChaos_nested_sum_eq_ofReal_norm`,
  `Papers.arxiv_2604_27181.isQSidonSystemWith_chaosFunction_iff_vilenkin`,
  `Papers.arxiv_2604_27181.isQSidonSystemWith_unionChaos_iff_vilenkin`.
- `Papers.arxiv_2604_27181.paleyWitnessIdxThreeTwo`,
  `Papers.arxiv_2604_27181.paleyChaosIndices_witness_three_two`.

## Source correspondence

- `Sidon-property.tex` (Section 1, lines 53–84):
  - `\eqref{Sidon}` (56–58): `MeasureTheory.IsQSidonSystemWith`, `MeasureTheory.IsQSidonSystem`,
    `MeasureTheory.IsSidonSystem`,
    `Papers.arxiv_2604_27181.isQSidonSystemWith_chaosFunction_iff_vilenkin`.
  - Lines 63–66: `Papers.arxiv_2604_27181.genRademacher`,
    `Papers.arxiv_2604_27181.genRademacher_eq_walsh`.
  - `\eqref{chaos}` (68–70): `Papers.arxiv_2604_27181.ChaosFreq`,
    `Papers.arxiv_2604_27181.ChaosDigit`, `Papers.arxiv_2604_27181.ChaosIndex`,
    `Papers.arxiv_2604_27181.chaosFunction`.
  - `\eqref{n}` (72–74): `Papers.arxiv_2604_27181.paleyIndex`,
    `Papers.arxiv_2604_27181.paleyChaosIndices`, `Papers.arxiv_2604_27181.paleyIndex_injective`,
    `Papers.arxiv_2604_27181.mem_paleyChaosIndices_iff`,
    `Papers.arxiv_2604_27181.paleyChaosIndices_disjoint`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_27181

/-! ### 1. Generalized Rademacher Functions -/

section GenRademacher

/-- The `k`-th base-`p` generalized Rademacher function on `[0, 1)`, given by
`R_k(x) = exp((2πi / p) * ⌊x * p^(k + 1)⌋)`. -/
noncomputable def genRademacher (p k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (Int.floor (x * (p : ℝ) ^ (k + 1)) : ℂ))

theorem genRademacher_def (p k : ℕ) (x : ℝ) :
    genRademacher p k x =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (Int.floor (x * (p : ℝ) ^ (k + 1)) : ℂ)) :=
  rfl

/-- Every generalized Rademacher function takes values on the complex unit circle. -/
theorem norm_genRademacher (p k : ℕ) (x : ℝ) : ‖genRademacher p k x‖ = 1 := by
  rw [genRademacher_def,
    show 2 * Real.pi * Complex.I / (p : ℂ) * (Int.floor (x * (p : ℝ) ^ (k + 1)) : ℂ) =
      ((2 * Real.pi / (p : ℝ) * (Int.floor (x * (p : ℝ) ^ (k + 1)) : ℝ) : ℝ) : ℂ) *
        Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For `0 < p` and `0 ≤ x`, `genRademacher p k x` equals `QMC.walshRoot p ^ QMC.realDigit p x k`.
-/
theorem genRademacher_eq_walshRoot {p : ℕ} (hp : 0 < p) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    genRademacher p k x = QMC.walshRoot p ^ QMC.realDigit p x k := by
  have hnonneg : 0 ≤ x * (p : ℝ) ^ (k + 1) := by positivity
  let n : ℕ := Nat.floor (x * (p : ℝ) ^ (k + 1))
  have hfl : Int.floor (x * (p : ℝ) ^ (k + 1)) = (n : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨Nat.floor_le hnonneg, Nat.lt_floor_add_one _⟩
  rw [genRademacher_def, hfl, Int.cast_natCast,
    show 2 * Real.pi * Complex.I / (p : ℂ) * (n : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) by ring,
    Complex.exp_nat_mul, ← QMC.walshRoot_def, ← QMC.walshRoot_pow_mod hp n, QMC.realDigit_def]

/-- On `[0, 1)` for `1 < p`, `genRademacher p k` agrees with `QMC.walsh p (p ^ k)`. -/
theorem genRademacher_eq_walsh {p : ℕ} (hp : 1 < p) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    genRademacher p k x = QMC.walsh p (p ^ k) x := by
  rw [genRademacher_eq_walshRoot (by omega) k hx.1]
  simpa using (QMC.walsh_single_digit hp hp x).symm

/-- On `[0, 1)` for `1 < p` and `l < p`, `genRademacher p k x ^ l = QMC.walsh p (l * p ^ k) x`. -/
theorem genRademacher_pow_eq_walsh {p : ℕ} (hp : 1 < p) {l : ℕ} (hl : l < p) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    genRademacher p k x ^ l = QMC.walsh p (l * p ^ k) x := by
  rw [genRademacher_eq_walshRoot (by omega) k hx.1, ← pow_mul, mul_comm _ l,
    ← QMC.walsh_single_digit hp hl x]

/-- Every generalized Rademacher function `genRademacher p k` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_genRademacher (p k : ℕ) : Measurable (genRademacher p k) := by
  change Measurable fun x ↦
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (Int.floor (x * (p : ℝ) ^ (k + 1)) : ℂ))
  have h1 : Measurable fun x : ℝ ↦ Int.floor (x * (p : ℝ) ^ (k + 1)) :=
    Int.measurable_floor.comp (continuous_id.mul continuous_const).measurable
  have h2 : Measurable fun x : ℝ ↦ (Int.floor (x * (p : ℝ) ^ (k + 1)) : ℂ) :=
    Measurable.of_discrete.comp h1
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul h2)

/-- Every generalized Rademacher function is `AEStronglyMeasurable` on `[0, 1)`. -/
theorem aestronglyMeasurable_genRademacher_Ico (p k : ℕ) :
    AEStronglyMeasurable (genRademacher p k) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (measurable_genRademacher p k).aestronglyMeasurable

end GenRademacher

/-! ### 2. Chaos Index Sets and Canonical Embeddings -/

section ChaosIndices

/-- Strictly increasing `d`-tuples of frequency indices `0 ≤ k₀ < k₁ < ⋯ < k_{d-1}`. -/
abbrev ChaosFreq (d : ℕ) := { k : Fin d → ℕ // StrictMono k }

/-- Nonzero base-`p` digits `{1, ..., p - 1}`. -/
abbrev ChaosDigit (p : ℕ) := ↥(Finset.Ico 1 p)

/-- Index set for the `d`-th order `p`-adic generalized Rademacher chaos system `A_d`. -/
abbrev ChaosIndex (p d : ℕ) := ChaosFreq d × (Fin d → ChaosDigit p)

/-- Strictly increasing `d`-tuples of frequency indices bounded by `N`. -/
abbrev ChaosFreqBound (d N : ℕ) := { k : Fin d → Fin (N + 1) // StrictMono k }

/-- Finite index set of `d`-th order `p`-adic chaos functions with frequencies at most `N`. -/
abbrev ChaosIndexBound (p d N : ℕ) := ChaosFreqBound d N × (Fin d → ChaosDigit p)

/-- Disjoint union of `s`-chaos index sets for `1 ≤ s ≤ d`. -/
abbrev UnionChaosIndex (p d : ℕ) := Σ s : ↥(Finset.Icc 1 d), ChaosIndex p s.1

/-- Cardinality of `ChaosDigit p` is `p - 1`. -/
theorem card_chaosDigit (p : ℕ) : Fintype.card (ChaosDigit p) = p - 1 := by
  simp [Nat.card_Ico]

/-- Canonical embedding from bounded frequency tuples `ChaosFreqBound d N` into `ChaosFreq d`. -/
def ChaosFreqBound.toChaosFreq {d N : ℕ} : ChaosFreqBound d N ↪ ChaosFreq d where
  toFun k := ⟨fun i ↦ (k.1 i).1, fun _ _ hab ↦ Fin.lt_def.mp (k.2 hab)⟩
  inj' _ _ h := Subtype.ext (funext fun i ↦
    Fin.val_injective (congrFun (congrArg Subtype.val h) i))

theorem ChaosFreqBound.toChaosFreq_def {d N : ℕ} :
    (ChaosFreqBound.toChaosFreq : ChaosFreqBound d N ↪ ChaosFreq d) =
      ⟨fun k ↦ ⟨fun i ↦ (k.1 i).1, fun _ _ hab ↦ Fin.lt_def.mp (k.2 hab)⟩, fun _ _ h ↦
        Subtype.ext (funext fun i ↦ Fin.val_injective (congrFun (congrArg Subtype.val h) i))⟩ := rfl

@[simp, grind =]
theorem ChaosFreqBound.toChaosFreq_apply {d N : ℕ} (k : ChaosFreqBound d N) (i : Fin d) :
    (ChaosFreqBound.toChaosFreq k).1 i = (k.1 i).1 := rfl

/-- Canonical embedding from bounded chaos indices `ChaosIndexBound p d N` into `ChaosIndex p d`.
-/
def ChaosIndexBound.toChaosIndex {p d N : ℕ} : ChaosIndexBound p d N ↪ ChaosIndex p d where
  toFun idx := (ChaosFreqBound.toChaosFreq idx.1, idx.2)
  inj' _ _ h := Prod.ext (ChaosFreqBound.toChaosFreq.injective (Prod.ext_iff.mp h).1)
    (Prod.ext_iff.mp h).2

theorem ChaosIndexBound.toChaosIndex_def {p d N : ℕ} :
    (ChaosIndexBound.toChaosIndex : ChaosIndexBound p d N ↪ ChaosIndex p d) =
      ⟨fun idx ↦ (ChaosFreqBound.toChaosFreq idx.1, idx.2), fun _ _ h ↦
        Prod.ext (ChaosFreqBound.toChaosFreq.injective (Prod.ext_iff.mp h).1)
          (Prod.ext_iff.mp h).2⟩ := rfl

@[simp, grind =]
theorem ChaosIndexBound.toChaosIndex_fst {p d N : ℕ} (idx : ChaosIndexBound p d N) :
    (ChaosIndexBound.toChaosIndex idx).1 = ChaosFreqBound.toChaosFreq idx.1 := rfl

@[simp, grind =]
theorem ChaosIndexBound.toChaosIndex_snd {p d N : ℕ} (idx : ChaosIndexBound p d N) :
    (ChaosIndexBound.toChaosIndex idx).2 = idx.2 := rfl

/-- Canonical embedding of `ChaosFreq d` into `ChaosIndex p d` induced by a sequence
`j : ℕ → ℕ` taking values in `{1, ..., p - 1}`. -/
def ChaosFreq.toChaosIndex {p d : ℕ} {j : ℕ → ℕ} (hj : ∀ m, j m ∈ Finset.Ico 1 p) :
    ChaosFreq d ↪ ChaosIndex p d where
  toFun k := (k, fun i ↦ ⟨j (k.1 i), hj (k.1 i)⟩)
  inj' _ _ h := (Prod.ext_iff.mp h).1

theorem ChaosFreq.toChaosIndex_def {p d : ℕ} {j : ℕ → ℕ} (hj : ∀ m, j m ∈ Finset.Ico 1 p) :
    (ChaosFreq.toChaosIndex hj : ChaosFreq d ↪ ChaosIndex p d) =
      ⟨fun k ↦ (k, fun i ↦ ⟨j (k.1 i), hj (k.1 i)⟩), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := rfl

@[simp, grind =]
theorem ChaosFreq.toChaosIndex_fst {p d : ℕ} {j : ℕ → ℕ} (hj : ∀ m, j m ∈ Finset.Ico 1 p)
    (k : ChaosFreq d) : (ChaosFreq.toChaosIndex hj k).1 = k := rfl

@[simp, grind =]
theorem ChaosFreq.toChaosIndex_snd {p d : ℕ} {j : ℕ → ℕ} (hj : ∀ m, j m ∈ Finset.Ico 1 p)
    (k : ChaosFreq d) (i : Fin d) : ((ChaosFreq.toChaosIndex hj k).2 i).1 = j (k.1 i) := rfl

/-- Canonical embedding of `ChaosIndex p s` into `UnionChaosIndex p d` for `s ∈ Finset.Icc 1 d`. -/
def ChaosIndex.toUnion {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d) :
    ChaosIndex p s ↪ UnionChaosIndex p d where
  toFun idx := ⟨⟨s, hs⟩, idx⟩
  inj' _ _ h := by simpa using h

theorem ChaosIndex.toUnion_def {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d) :
    (ChaosIndex.toUnion hs : ChaosIndex p s ↪ UnionChaosIndex p d) =
      ⟨fun idx ↦ ⟨⟨s, hs⟩, idx⟩, fun _ _ h ↦ by simpa using h⟩ := rfl

@[simp, grind =]
theorem ChaosIndex.toUnion_apply {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d)
    (idx : ChaosIndex p s) : ChaosIndex.toUnion hs idx = ⟨⟨s, hs⟩, idx⟩ := rfl

/-- Every finite set of chaos indices `s : Finset (ChaosIndex p d)` is the image of a finite set
of bounded chaos indices `s' : Finset (ChaosIndexBound p d N)` for some `N : ℕ`. -/
theorem exists_finset_chaosIndexBound {p d : ℕ} (s : Finset (ChaosIndex p d)) :
    ∃ (N : ℕ) (s' : Finset (ChaosIndexBound p d N)),
      s'.map ChaosIndexBound.toChaosIndex = s := by
  classical
  let N : ℕ := s.sup fun idx ↦ Finset.univ.sup idx.1.1
  let s' : Finset (ChaosIndexBound p d N) :=
    s.preimage ChaosIndexBound.toChaosIndex ChaosIndexBound.toChaosIndex.injective.injOn
  refine ⟨N, s', ?_⟩
  ext idx
  rw [Finset.mem_map]
  refine ⟨fun ⟨_, hidx', h⟩ ↦ h ▸ Finset.mem_preimage.mp hidx', fun hidx ↦ ?_⟩
  have hlt : ∀ i : Fin d, idx.1.1 i < N + 1 := fun i ↦ by
    have h1 := Finset.le_sup (f := idx.1.1) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun j : ChaosIndex p d ↦ Finset.univ.sup j.1.1) hidx
    omega
  let idx' : ChaosIndexBound p d N :=
    (⟨fun i ↦ ⟨idx.1.1 i, hlt i⟩, fun _ _ hab ↦ idx.1.2 hab⟩, idx.2)
  have hto : ChaosIndexBound.toChaosIndex idx' = idx := by ext i <;> rfl
  exact ⟨idx', Finset.mem_preimage.mpr (hto ▸ hidx), hto⟩

end ChaosIndices

/-! ### 3. Chaos Functions and Single-Sequence Subsystems -/

section ChaosFunctions

/-- The `d`-th order `p`-adic generalized Rademacher chaos function
`R_{k_1}^{l_1}(x) ⋯ R_{k_d}^{l_d}(x)`. -/
noncomputable def chaosFunction (p d : ℕ) (idx : ChaosIndex p d) (x : ℝ) : ℂ :=
  ∏ i : Fin d, genRademacher p (idx.1.1 i) x ^ (idx.2 i).1

theorem chaosFunction_def (p d : ℕ) (idx : ChaosIndex p d) (x : ℝ) :
    chaosFunction p d idx x = ∏ i : Fin d, genRademacher p (idx.1.1 i) x ^ (idx.2 i).1 := rfl

/-- Every generalized Rademacher chaos function has unit modulus everywhere. -/
theorem norm_chaosFunction (p d : ℕ) (idx : ChaosIndex p d) (x : ℝ) :
    ‖chaosFunction p d idx x‖ = 1 := by
  rw [chaosFunction_def, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, norm_genRademacher, one_pow]

/-- Every generalized Rademacher chaos function is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_chaosFunction (p d : ℕ) (idx : ChaosIndex p d) :
    Measurable (chaosFunction p d idx) := by
  change Measurable fun x ↦ ∏ i : Fin d, genRademacher p (idx.1.1 i) x ^ (idx.2 i).1
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_genRademacher p (idx.1.1 i)).pow_const (idx.2 i).1

/-- Every generalized Rademacher chaos function is `AEStronglyMeasurable` on `[0, 1)`. -/
theorem aestronglyMeasurable_chaosFunction_Ico (p d : ℕ) (idx : ChaosIndex p d) :
    AEStronglyMeasurable (chaosFunction p d idx) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (measurable_chaosFunction p d idx).aestronglyMeasurable

/-- The `d`-th order `p`-adic Rademacher chaos function with exponents prescribed by `j : ℕ → ℕ`:
`R_{k_1}^{j(k_1)}(x) ⋯ R_{k_d}^{j(k_d)}(x)`. -/
noncomputable def singleJChaosFunction (p d : ℕ) (j : ℕ → ℕ) (k : ChaosFreq d) (x : ℝ) : ℂ :=
  ∏ i : Fin d, genRademacher p (k.1 i) x ^ (j (k.1 i))

theorem singleJChaosFunction_def (p d : ℕ) (j : ℕ → ℕ) (k : ChaosFreq d) (x : ℝ) :
    singleJChaosFunction p d j k x = ∏ i : Fin d, genRademacher p (k.1 i) x ^ (j (k.1 i)) := rfl

/-- Every fixed-sequence Rademacher chaos function has unit modulus everywhere. -/
theorem norm_singleJChaosFunction (p d : ℕ) (j : ℕ → ℕ) (k : ChaosFreq d) (x : ℝ) :
    ‖singleJChaosFunction p d j k x‖ = 1 := by
  rw [singleJChaosFunction_def, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, norm_genRademacher, one_pow]

/-- Every fixed-sequence Rademacher chaos function is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_singleJChaosFunction (p d : ℕ) (j : ℕ → ℕ) (k : ChaosFreq d) :
    Measurable (singleJChaosFunction p d j k) := by
  change Measurable fun x ↦ ∏ i : Fin d, genRademacher p (k.1 i) x ^ (j (k.1 i))
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_genRademacher p (k.1 i)).pow_const (j (k.1 i))

/-- Every fixed-sequence Rademacher chaos function is `AEStronglyMeasurable` on `[0, 1)`. -/
theorem aestronglyMeasurable_singleJChaosFunction_Ico (p d : ℕ) (j : ℕ → ℕ) (k : ChaosFreq d) :
    AEStronglyMeasurable (singleJChaosFunction p d j k)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (measurable_singleJChaosFunction p d j k).aestronglyMeasurable

/-- Identification of `singleJChaosFunction` with `chaosFunction` along `ChaosFreq.toChaosIndex`.
-/
theorem singleJChaosFunction_eq_chaosFunction {p d : ℕ} {j : ℕ → ℕ}
    (hj : ∀ m, j m ∈ Finset.Ico 1 p) (k : ChaosFreq d) (x : ℝ) :
    singleJChaosFunction p d j k x = chaosFunction p d (ChaosFreq.toChaosIndex hj k) x := rfl

/-- Chaos function indexed by the union `UnionChaosIndex p d = \bigsqcup_{s=1}^d A_s`. -/
noncomputable def unionChaosFunction (p d : ℕ) (u : UnionChaosIndex p d) (x : ℝ) : ℂ :=
  chaosFunction p u.1.1 u.2 x

theorem unionChaosFunction_def (p d : ℕ) (u : UnionChaosIndex p d) (x : ℝ) :
    unionChaosFunction p d u x = chaosFunction p u.1.1 u.2 x := rfl

@[simp, grind =]
theorem unionChaosFunction_mk {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d)
    (idx : ChaosIndex p s) (x : ℝ) :
    unionChaosFunction p d ⟨⟨s, hs⟩, idx⟩ x = chaosFunction p s idx x := rfl

@[grind =]
theorem unionChaosFunction_toUnion {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d)
    (idx : ChaosIndex p s) (x : ℝ) :
    unionChaosFunction p d (ChaosIndex.toUnion hs idx) x = chaosFunction p s idx x := rfl

/-- Every union chaos function has unit modulus everywhere. -/
theorem norm_unionChaosFunction (p d : ℕ) (u : UnionChaosIndex p d) (x : ℝ) :
    ‖unionChaosFunction p d u x‖ = 1 :=
  norm_chaosFunction p u.1.1 u.2 x

/-- Every union chaos function is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_unionChaosFunction (p d : ℕ) (u : UnionChaosIndex p d) :
    Measurable (unionChaosFunction p d u) :=
  measurable_chaosFunction p u.1.1 u.2

/-- Every union chaos function is `AEStronglyMeasurable` on `[0, 1)`. -/
theorem aestronglyMeasurable_unionChaosFunction_Ico (p d : ℕ) (u : UnionChaosIndex p d) :
    AEStronglyMeasurable (unionChaosFunction p d u) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (measurable_unionChaosFunction p d u).aestronglyMeasurable

end ChaosFunctions

/-! ### 4. Paley Enumeration and Base-`p` Digit Characterization -/

section PaleyEnumeration

/-- The Paley index `n = ∑ i, l_i * p ^ k_i` corresponding to `(k, l) : ChaosIndex p d`. -/
def paleyIndex (p d : ℕ) (idx : ChaosIndex p d) : ℕ :=
  ∑ i : Fin d, (idx.2 i).1 * p ^ (idx.1.1 i)

theorem paleyIndex_def (p d : ℕ) (idx : ChaosIndex p d) :
    paleyIndex p d idx = ∑ i : Fin d, (idx.2 i).1 * p ^ (idx.1.1 i) := rfl

/-- The set `N_d` of Paley indices corresponding to the `d`-th order chaos system `A_d`. -/
def paleyChaosIndices (p d : ℕ) : Set ℕ :=
  Set.range (paleyIndex p d)

theorem paleyChaosIndices_def (p d : ℕ) :
    paleyChaosIndices p d = Set.range (paleyIndex p d) := rfl

@[simp, grind =]
theorem mem_paleyChaosIndices (p d n : ℕ) :
    n ∈ paleyChaosIndices p d ↔ ∃ idx : ChaosIndex p d, paleyIndex p d idx = n := Iff.rfl

private lemma strictMono_eq_of_image_eq {d : ℕ} {k₁ k₂ : Fin d → ℕ}
    (hk₁ : StrictMono k₁) (hk₂ : StrictMono k₂)
    (him : Finset.univ.image k₁ = Finset.univ.image k₂) : k₁ = k₂ := by
  classical
  have h : ∀ n (hn : n < d), k₁ ⟨n, hn⟩ = k₂ ⟨n, hn⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let i : Fin d := ⟨n, hn⟩
      by_contra hne
      have hmem₁ : k₁ i ∈ Finset.univ.image k₂ :=
        him ▸ Finset.mem_image_of_mem k₁ (Finset.mem_univ i)
      have hmem₂ : k₂ i ∈ Finset.univ.image k₁ :=
        him.symm ▸ Finset.mem_image_of_mem k₂ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem₁ with ⟨j₂, _, hj₂⟩
      rcases Finset.mem_image.mp hmem₂ with ⟨j₁, _, hj₁⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hj₂_lt : j₂ < i := hk₂.lt_iff_lt.mp (hj₂.symm ▸ hlt)
        have h_eq : k₁ j₂ = k₂ j₂ := ih j₂.1 hj₂_lt j₂.2
        have h_lt : k₁ j₂ < k₁ i := hk₁ hj₂_lt
        omega
      · have hj₁_lt : j₁ < i := hk₁.lt_iff_lt.mp (hj₁.symm ▸ hgt)
        have h_eq : k₁ j₁ = k₂ j₁ := ih j₁.1 hj₁_lt j₁.2
        have h_lt : k₂ j₁ < k₂ i := hk₂ hj₁_lt
        omega
  exact funext fun i ↦ h i.1 i.2

private lemma paleyIndex_digits_spec {p : ℕ} (hp : 1 < p) {d : ℕ} (idx : ChaosIndex p d) :
    let M : ℕ := (Finset.univ.image idx.1.1).sup Nat.succ
    paleyIndex p d idx < p ^ M ∧
      ∀ m : ℕ, QMC.digit p (paleyIndex p d idx) m =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ idx.1.1 i = m), (idx.2 i).1 := by
  classical
  intro M
  let digits : ℕ → ℕ :=
    fun m ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ idx.1.1 i = m), (idx.2 i).1
  have hk_lt : ∀ i : Fin d, idx.1.1 i < M := fun i ↦ Nat.lt_of_succ_le
    (Finset.le_sup (f := Nat.succ) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hdig_lt : ∀ m : ℕ, digits m < p := fun m ↦ by
    by_cases hm : ∃ i : Fin d, idx.1.1 i = m
    · rcases hm with ⟨i, hi⟩
      have hfilt : Finset.univ.filter (fun j : Fin d ↦ idx.1.1 j = m) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj ↦ idx.1.2.injective (hj.trans hi.symm), fun hj ↦ hj ▸ hi⟩
      have hmem := Finset.mem_Ico.mp (idx.2 i).2
      dsimp only [digits]
      rw [hfilt, Finset.sum_singleton]
      exact hmem.2
    · have hfilt : Finset.univ.filter (fun j : Fin d ↦ idx.1.1 j = m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ hm ⟨j, hj⟩
      dsimp only [digits]
      rw [hfilt, Finset.sum_empty]
      omega
  have hsum : ∑ m ∈ Finset.range M, digits m * p ^ m = paleyIndex p d idx := by
    calc ∑ m ∈ Finset.range M, digits m * p ^ m
        = ∑ m ∈ Finset.range M, ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ idx.1.1 i = m),
            (idx.2 i).1 * p ^ m := Finset.sum_congr rfl fun m _ ↦ Finset.sum_mul _ _ _
      _ = ∑ m ∈ Finset.range M, ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ idx.1.1 i = m),
            (idx.2 i).1 * p ^ (idx.1.1 i) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2]
      _ = paleyIndex p d idx :=
          Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_range.mpr (hk_lt i)) _
  have hlt : paleyIndex p d idx < p ^ M := by
    rw [← hsum]
    exact QMC.sum_lt_pow_of_digits_lt (by omega) fun m _ ↦ hdig_lt m
  refine ⟨hlt, fun m ↦ ?_⟩
  by_cases hm : m < M
  · rw [← hsum]
    exact QMC.digit_sum_mul_pow (by omega) (fun j _ ↦ hdig_lt j) hm
  · push Not at hm
    have hzero := QMC.digit_eq_zero_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by omega) hm))
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ idx.1.1 i = m) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by have := hk_lt i; omega
    rw [hzero, hfilt, Finset.sum_empty]

/-- At each selected frequency `idx.1.1 i`, the base-`p` digit of `paleyIndex p d idx` equals
`(idx.2 i).1`. -/
theorem digit_paleyIndex_apply {p : ℕ} (hp : 1 < p) {d : ℕ} (idx : ChaosIndex p d) (i : Fin d) :
    QMC.digit p (paleyIndex p d idx) (idx.1.1 i) = (idx.2 i).1 := by
  classical
  rw [(paleyIndex_digits_spec hp idx).2 (idx.1.1 i)]
  have hfilt : Finset.univ.filter (fun j : Fin d ↦ idx.1.1 j = idx.1.1 i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ idx.1.2.injective hj, fun hj ↦ hj ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- Off the range of `idx.1.1`, every base-`p` digit of `paleyIndex p d idx` vanishes. -/
theorem digit_paleyIndex_of_notMem {p : ℕ} (hp : 1 < p) {d : ℕ} (idx : ChaosIndex p d)
    {m : ℕ} (hm : m ∉ Set.range idx.1.1) :
    QMC.digit p (paleyIndex p d idx) m = 0 := by
  classical
  rw [(paleyIndex_digits_spec hp idx).2 m]
  have hfilt : Finset.univ.filter (fun j : Fin d ↦ idx.1.1 j = m) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ hm ⟨j, hj⟩
  rw [hfilt, Finset.sum_empty]

/-- The nonzero base-`p` digit positions of `paleyIndex p d idx` are the image of `idx.1.1`. -/
theorem nonzeroDigitPositions_paleyIndex {p : ℕ} (hp : 1 < p) {d : ℕ} (idx : ChaosIndex p d) :
    QMC.nonzeroDigitPositions p (paleyIndex p d idx) = Finset.univ.image idx.1.1 := by
  ext m
  rw [QMC.mem_nonzeroDigitPositions hp, Finset.mem_image]
  constructor
  · intro hne
    by_contra hnot
    exact hne (digit_paleyIndex_of_notMem hp idx fun ⟨i, hi⟩ ↦ hnot ⟨i, Finset.mem_univ i, hi⟩)
  · rintro ⟨i, _, rfl⟩
    rw [digit_paleyIndex_apply hp idx i]
    have hmem := Finset.mem_Ico.mp (idx.2 i).2
    omega

/-- For `1 < p`, the Paley index map `paleyIndex p d : ChaosIndex p d → ℕ` is injective. -/
theorem paleyIndex_injective {p : ℕ} (hp : 1 < p) (d : ℕ) :
    Function.Injective (paleyIndex p d) := by
  intro idx₁ idx₂ heq
  have him : Finset.univ.image idx₁.1.1 = Finset.univ.image idx₂.1.1 := by
    rw [← nonzeroDigitPositions_paleyIndex hp idx₁, ← nonzeroDigitPositions_paleyIndex hp idx₂, heq]
  have hk : idx₁.1 = idx₂.1 := Subtype.ext (strictMono_eq_of_image_eq idx₁.1.2 idx₂.1.2 him)
  have hl : idx₁.2 = idx₂.2 := by
    funext i
    apply Subtype.ext
    have hdig : QMC.digit p (paleyIndex p d idx₁) (idx₁.1.1 i) =
        QMC.digit p (paleyIndex p d idx₂) (idx₂.1.1 i) := by rw [heq, hk]
    rwa [digit_paleyIndex_apply hp idx₁ i, digit_paleyIndex_apply hp idx₂ i] at hdig
  exact Prod.ext hk hl

/-- For `1 < p`, `n ∈ paleyChaosIndices p d` if and only if the base-`p` expansion of `n` has
exactly `d` nonzero digits. -/
theorem mem_paleyChaosIndices_iff {p : ℕ} (hp : 1 < p) {d n : ℕ} :
    n ∈ paleyChaosIndices p d ↔ (QMC.nonzeroDigitPositions p n).card = d := by
  constructor
  · rintro ⟨idx, rfl⟩
    rw [nonzeroDigitPositions_paleyIndex hp idx,
      Finset.card_image_of_injective _ idx.1.2.injective, Finset.card_fin]
  · intro hcard
    let S : Finset ℕ := QMC.nonzeroDigitPositions p n
    let emb : Fin d ↪o ℕ := S.orderEmbOfFin hcard
    let k : ChaosFreq d := ⟨emb, emb.strictMono⟩
    have hl_mem : ∀ i : Fin d, QMC.digit p n (k.1 i) ∈ Finset.Ico 1 p := fun i ↦
      Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((QMC.mem_nonzeroDigitPositions hp).mp
        (Finset.orderEmbOfFin_mem S hcard i)), QMC.digit_lt (by omega) n (k.1 i)⟩
    let idx : ChaosIndex p d := (k, fun i ↦ ⟨QMC.digit p n (k.1 i), hl_mem i⟩)
    refine ⟨idx, ?_⟩
    have hsum_emb : paleyIndex p d idx = ∑ m ∈ S, QMC.digit p n m * p ^ m := by
      rw [paleyIndex_def]
      refine Finset.sum_bij (fun i _ ↦ k.1 i) (fun i _ ↦ Finset.orderEmbOfFin_mem S hcard i)
        (fun _ _ _ _ h ↦ emb.injective h) ?_ (fun _ _ ↦ rfl)
      intro m hm
      have hmem : m ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hm
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hsum_range : ∑ m ∈ S, QMC.digit p n m * p ^ m =
        ∑ m ∈ Finset.range (QMC.digitLen p n), QMC.digit p n m * p ^ m := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hmnot ↦ ?_
      have h0 : QMC.digit p n m = 0 := by
        by_contra hne
        exact hmnot ((QMC.mem_nonzeroDigitPositions hp).mpr hne)
      rw [h0, zero_mul]
    rw [hsum_emb, hsum_range]
    exact QMC.sum_digit_mul_pow hp (QMC.lt_pow_digitLen hp)

/-- For `1 < p`, `paleyChaosIndices p s` and `paleyChaosIndices p d` are disjoint when `s ≠ d`. -/
theorem paleyChaosIndices_disjoint {p : ℕ} (hp : 1 < p) {s d : ℕ} (hsd : s ≠ d) :
    Disjoint (paleyChaosIndices p s) (paleyChaosIndices p d) :=
  Set.disjoint_left.mpr fun _ hns hnd ↦
    hsd (((mem_paleyChaosIndices_iff hp).mp hns).symm.trans
      ((mem_paleyChaosIndices_iff hp).mp hnd))

/-- The Paley index of a union chaos index `u : UnionChaosIndex p d`. -/
def unionPaleyIndex (p d : ℕ) (u : UnionChaosIndex p d) : ℕ :=
  paleyIndex p u.1.1 u.2

theorem unionPaleyIndex_def (p d : ℕ) (u : UnionChaosIndex p d) :
    unionPaleyIndex p d u = paleyIndex p u.1.1 u.2 := rfl

@[simp, grind =]
theorem unionPaleyIndex_mk {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d) (idx : ChaosIndex p s) :
    unionPaleyIndex p d ⟨⟨s, hs⟩, idx⟩ = paleyIndex p s idx := rfl

@[grind =]
theorem unionPaleyIndex_toUnion {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d) (idx : ChaosIndex p s) :
    unionPaleyIndex p d (ChaosIndex.toUnion hs idx) = paleyIndex p s idx := rfl

/-- For `1 < p`, `unionPaleyIndex p d : UnionChaosIndex p d → ℕ` is injective. -/
theorem unionPaleyIndex_injective {p : ℕ} (hp : 1 < p) (d : ℕ) :
    Function.Injective (unionPaleyIndex p d) := by
  rintro ⟨⟨s₁, hs₁⟩, idx₁⟩ ⟨⟨s₂, hs₂⟩, idx₂⟩ heq
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (paleyChaosIndices_disjoint hp hne)
      ⟨idx₁, rfl⟩ ⟨idx₂, heq.symm⟩
  subst hs_eq
  have hidx : idx₁ = idx₂ := paleyIndex_injective hp s₁ heq
  subst hidx
  rfl

end PaleyEnumeration

/-! ### 5. Walsh Correspondence and `[0, 1)`-to-`VilenkinGroup p` $L^\infty$ Bridges -/

section Bridges

/-- On `[0, 1)` for `1 < p`, every generalized Rademacher chaos function equals the base-`p`
Walsh function indexed by `paleyIndex p d idx`. -/
theorem chaosFunction_eq_walsh_paleyIndex {p : ℕ} (hp : 1 < p) {d : ℕ}
    (idx : ChaosIndex p d) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    chaosFunction p d idx x = QMC.walsh p (paleyIndex p d idx) x := by
  let M : ℕ := (Finset.univ.image idx.1.1).sup Nat.succ
  have hM : QMC.digitLen p (paleyIndex p d idx) ≤ M :=
    QMC.digitLen_le_of_lt_pow (paleyIndex_digits_spec hp idx).1
  have hsub : Finset.univ.image idx.1.1 ⊆ Finset.range M := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hm))
  rw [QMC.walsh_eq_prod_of_le hp hM x]
  symm
  calc ∏ m ∈ Finset.range M,
        QMC.walshRoot p ^ (QMC.digit p (paleyIndex p d idx) m * QMC.realDigit p x m)
      = ∏ m ∈ Finset.univ.image idx.1.1,
          QMC.walshRoot p ^ (QMC.digit p (paleyIndex p d idx) m * QMC.realDigit p x m) := by
        symm
        refine Finset.prod_subset hsub fun m _ hmnot ↦ ?_
        have hnot_range : m ∉ Set.range idx.1.1 := fun ⟨i, hi⟩ ↦
          hmnot (Finset.mem_image_of_mem idx.1.1 (Finset.mem_univ i) |> fun h ↦ hi ▸ h)
        rw [digit_paleyIndex_of_notMem hp idx hnot_range, zero_mul, pow_zero]
    _ = ∏ i : Fin d,
          QMC.walshRoot p ^
            (QMC.digit p (paleyIndex p d idx) (idx.1.1 i) * QMC.realDigit p x (idx.1.1 i)) :=
        Finset.prod_image fun a _ b _ hab ↦ idx.1.2.injective hab
    _ = chaosFunction p d idx x := by
        rw [chaosFunction_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [digit_paleyIndex_apply hp idx i, genRademacher_eq_walshRoot (by omega) (idx.1.1 i) hx.1,
          ← pow_mul, mul_comm _ (idx.2 i).1]

/-- On `[0, 1)` for `1 < p`, every union chaos function equals the Walsh function
`QMC.walsh p (unionPaleyIndex p d u)`. -/
theorem unionChaosFunction_eq_walsh_unionPaleyIndex {p : ℕ} (hp : 1 < p) {d : ℕ}
    (u : UnionChaosIndex p d) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    unionChaosFunction p d u x = QMC.walsh p (unionPaleyIndex p d u) x :=
  chaosFunction_eq_walsh_paleyIndex hp u.2 hx

/-- Vilenkin--Crestenson character on `VilenkinGroup p` for `idx : ChaosIndex p d`. -/
noncomputable def vilenkinChaosChar (p d : ℕ) (idx : ChaosIndex p d) (g : VilenkinGroup p) : ℂ :=
  vilenkinChar p (paleyIndex p d idx) g

theorem vilenkinChaosChar_def (p d : ℕ) (idx : ChaosIndex p d) (g : VilenkinGroup p) :
    vilenkinChaosChar p d idx g = vilenkinChar p (paleyIndex p d idx) g := rfl

/-- Every Vilenkin chaos character takes values on the complex unit circle. -/
theorem norm_vilenkinChaosChar (p d : ℕ) (idx : ChaosIndex p d) (g : VilenkinGroup p) :
    ‖vilenkinChaosChar p d idx g‖ = 1 :=
  norm_vilenkinChar p (paleyIndex p d idx) g

/-- Continuity of `vilenkinChaosChar p d idx` on `VilenkinGroup p`. -/
@[continuity, fun_prop]
theorem continuous_vilenkinChaosChar (p d : ℕ) (idx : ChaosIndex p d) :
    Continuous (vilenkinChaosChar p d idx) :=
  continuous_vilenkinChar p (paleyIndex p d idx)

/-- Factorization of `vilenkinChaosChar p d idx` as a product of powers of coordinate characters. -/
theorem vilenkinChaosChar_eq_prod {p : ℕ} (hp : 1 < p) {d : ℕ} (idx : ChaosIndex p d)
    (g : VilenkinGroup p) :
    vilenkinChaosChar p d idx g =
      ∏ i : Fin d, vilenkinCoordChar p (idx.1.1 i) g ^ (idx.2 i).1 := by
  rw [vilenkinChaosChar_def, vilenkinChar_def, nonzeroDigitPositions_paleyIndex hp idx,
    Finset.prod_image fun a _ b _ hab ↦ idx.1.2.injective hab]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [digit_paleyIndex_apply hp idx i]

/-- Additivity-to-multiplicativity of Vilenkin chaos characters. -/
theorem vilenkinChaosChar_add {p : ℕ} [NeZero p] (d : ℕ) (idx : ChaosIndex p d)
    (g h : VilenkinGroup p) :
    vilenkinChaosChar p d idx (g + h) =
      vilenkinChaosChar p d idx g * vilenkinChaosChar p d idx h :=
  vilenkinChar_add (paleyIndex p d idx) g h

/-- Complex conjugation of a Vilenkin chaos character corresponds to negation on `VilenkinGroup p`.
-/
theorem star_vilenkinChaosChar {p : ℕ} [NeZero p] (d : ℕ) (idx : ChaosIndex p d)
    (g : VilenkinGroup p) :
    star (vilenkinChaosChar p d idx g) = vilenkinChaosChar p d idx (-g) :=
  star_vilenkinChar (paleyIndex p d idx) g

/-- Every Vilenkin chaos character agrees `vilenkinHaar p`-almost everywhere with the pullback of
`chaosFunction p d idx` along `vilenkinToUnit p`. -/
theorem vilenkinChaosChar_eq_chaosFunction_ae {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    (idx : ChaosIndex p d) :
    vilenkinChaosChar p d idx =ᵐ[vilenkinHaar p]
      fun g ↦ chaosFunction p d idx (vilenkinToUnit p g) := by
  filter_upwards [ae_vilenkinToUnit_mem_Ico_and_realDigit (p := p) hp,
    vilenkinChar_eq_walsh_ae hp (paleyIndex p d idx)] with g hg hwalsh
  rw [vilenkinChaosChar_def, hwalsh, chaosFunction_eq_walsh_paleyIndex hp idx hg.1]

/-- Finite linear combination of Vilenkin chaos characters packaged as `C(VilenkinGroup p, ℂ)`. -/
noncomputable def vilenkinChaosPoly (p d : ℕ) (s : Finset (ChaosIndex p d))
    (c : ChaosIndex p d → ℂ) : C(VilenkinGroup p, ℂ) where
  toFun g := ∑ idx ∈ s, c idx * vilenkinChaosChar p d idx g
  continuous_toFun := continuous_finsetSum s fun idx _ ↦
    continuous_const.mul (continuous_vilenkinChaosChar p d idx)

theorem vilenkinChaosPoly_def (p d : ℕ) (s : Finset (ChaosIndex p d)) (c : ChaosIndex p d → ℂ) :
    (vilenkinChaosPoly p d s c : VilenkinGroup p → ℂ) =
      fun g ↦ ∑ idx ∈ s, c idx * vilenkinChaosChar p d idx g := rfl

@[simp, grind =]
theorem vilenkinChaosPoly_apply (p d : ℕ) (s : Finset (ChaosIndex p d))
    (c : ChaosIndex p d → ℂ) (g : VilenkinGroup p) :
    vilenkinChaosPoly p d s c g = ∑ idx ∈ s, c idx * vilenkinChaosChar p d idx g := rfl

/-- Vilenkin--Crestenson character on `VilenkinGroup p` for `u : UnionChaosIndex p d`. -/
noncomputable def vilenkinUnionChaosChar (p d : ℕ) (u : UnionChaosIndex p d)
    (g : VilenkinGroup p) : ℂ :=
  vilenkinChar p (unionPaleyIndex p d u) g

theorem vilenkinUnionChaosChar_def (p d : ℕ) (u : UnionChaosIndex p d) (g : VilenkinGroup p) :
    vilenkinUnionChaosChar p d u g = vilenkinChar p (unionPaleyIndex p d u) g := rfl

/-- Every union Vilenkin chaos character takes values on the complex unit circle. -/
theorem norm_vilenkinUnionChaosChar (p d : ℕ) (u : UnionChaosIndex p d) (g : VilenkinGroup p) :
    ‖vilenkinUnionChaosChar p d u g‖ = 1 :=
  norm_vilenkinChar p (unionPaleyIndex p d u) g

/-- Continuity of `vilenkinUnionChaosChar p d u` on `VilenkinGroup p`. -/
@[continuity, fun_prop]
theorem continuous_vilenkinUnionChaosChar (p d : ℕ) (u : UnionChaosIndex p d) :
    Continuous (vilenkinUnionChaosChar p d u) :=
  continuous_vilenkinChar p (unionPaleyIndex p d u)

@[simp, grind =]
theorem vilenkinUnionChaosChar_mk {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d)
    (idx : ChaosIndex p s) (g : VilenkinGroup p) :
    vilenkinUnionChaosChar p d ⟨⟨s, hs⟩, idx⟩ g = vilenkinChaosChar p s idx g := rfl

@[grind =]
theorem vilenkinUnionChaosChar_toUnion {p d s : ℕ} (hs : s ∈ Finset.Icc 1 d)
    (idx : ChaosIndex p s) (g : VilenkinGroup p) :
    vilenkinUnionChaosChar p d (ChaosIndex.toUnion hs idx) g = vilenkinChaosChar p s idx g := rfl

/-- Finite linear combination of union Vilenkin chaos characters in `C(VilenkinGroup p, ℂ)`. -/
noncomputable def vilenkinUnionChaosPoly (p d : ℕ) (S : Finset (UnionChaosIndex p d))
    (c : UnionChaosIndex p d → ℂ) : C(VilenkinGroup p, ℂ) where
  toFun g := ∑ u ∈ S, c u * vilenkinUnionChaosChar p d u g
  continuous_toFun := continuous_finsetSum S fun u _ ↦
    continuous_const.mul (continuous_vilenkinUnionChaosChar p d u)

theorem vilenkinUnionChaosPoly_def (p d : ℕ) (S : Finset (UnionChaosIndex p d))
    (c : UnionChaosIndex p d → ℂ) :
    (vilenkinUnionChaosPoly p d S c : VilenkinGroup p → ℂ) =
      fun g ↦ ∑ u ∈ S, c u * vilenkinUnionChaosChar p d u g := rfl

@[simp, grind =]
theorem vilenkinUnionChaosPoly_apply (p d : ℕ) (S : Finset (UnionChaosIndex p d))
    (c : UnionChaosIndex p d → ℂ) (g : VilenkinGroup p) :
    vilenkinUnionChaosPoly p d S c g = ∑ u ∈ S, c u * vilenkinUnionChaosChar p d u g := rfl

private lemma eLpNormEssSup_inj_walsh_bridge {ι : Type*} {p : ℕ} [NeZero p] (hp : 1 < p)
    (φ : ι → ℕ) (hφ : Function.Injective φ) (f : ι → ℝ → ℂ)
    (hf_eq : ∀ i, ∀ x ∈ Set.Ico (0 : ℝ) 1, f i x = QMC.walsh p (φ i) x)
    (s : Finset ι) (c : ι → ℂ) (F : C(VilenkinGroup p, ℂ))
    (hF : ∀ g, F g = ∑ i ∈ s, c i * vilenkinChar p (φ i) g) :
    eLpNormEssSup (fun x ↦ ∑ i ∈ s, c i * f i x) (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      eLpNormEssSup (fun g ↦ ∑ i ∈ s, c i * vilenkinChar p (φ i) g) (vilenkinHaar p) ∧
    eLpNormEssSup (fun g ↦ ∑ i ∈ s, c i * vilenkinChar p (φ i) g) (vilenkinHaar p) =
      ENNReal.ofReal ‖F‖ := by
  classical
  let emb : ι ↪ ℕ := ⟨φ, hφ⟩
  let sNat : Finset ℕ := s.map emb
  let cNat : ℕ → ℂ := Function.extend φ c 0
  have hcNat : ∀ i, cNat (φ i) = c i := fun i ↦ hφ.extend_apply c 0 i
  have hemb : ∀ i, emb i = φ i := fun _ ↦ rfl
  have h_ae_unit :
      (fun x ↦ ∑ i ∈ s, c i * f i x) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
        fun x ↦ ∑ n ∈ sNat, cNat n * QMC.walsh p n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hemb i, hcNat i, hf_eq i x hx]
  have h_haar_eq :
      (fun g ↦ ∑ i ∈ s, c i * vilenkinChar p (φ i) g) =
        fun g ↦ ∑ n ∈ sNat, cNat n * vilenkinChar p n g := by
    ext g
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hemb i, hcNat i]
  have hF_eq : F = vilenkinCharPoly p sNat cNat := by
    ext g
    rw [hF g, vilenkinCharPoly_apply, ← congrFun h_haar_eq g]
  obtain ⟨h1, h2⟩ := eLpNormEssSup_walsh_sum_eq_vilenkin hp sNat cNat
  rw [eLpNormEssSup_congr_ae h_ae_unit, h_haar_eq]
  refine ⟨h1, ?_⟩
  rw [h2, hF_eq]

/-- Transfer of `L^∞([0, 1))` essential suprema of `d`-th order Rademacher chaos polynomials to
`VilenkinGroup p` and uniform norms of `vilenkinChaosPoly`. -/
theorem eLpNormEssSup_chaos_sum_eq_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    (s : Finset (ChaosIndex p d)) (c : ChaosIndex p d → ℂ) :
    eLpNormEssSup (fun x ↦ ∑ idx ∈ s, c idx * chaosFunction p d idx x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      eLpNormEssSup (fun g ↦ ∑ idx ∈ s, c idx * vilenkinChaosChar p d idx g) (vilenkinHaar p) ∧
    eLpNormEssSup (fun g ↦ ∑ idx ∈ s, c idx * vilenkinChaosChar p d idx g) (vilenkinHaar p) =
      ENNReal.ofReal ‖vilenkinChaosPoly p d s c‖ :=
  eLpNormEssSup_inj_walsh_bridge hp (paleyIndex p d) (paleyIndex_injective hp d)
    (chaosFunction p d) (fun idx _ hx ↦ chaosFunction_eq_walsh_paleyIndex hp idx hx) s c
    (vilenkinChaosPoly p d s c) (fun g ↦ vilenkinChaosPoly_apply p d s c g)

/-- Identification of the `L^∞([0, 1))` essential supremum of any finite `d`-th order Rademacher
chaos polynomial with the uniform norm of `vilenkinChaosPoly p d s c`. -/
theorem eLpNormEssSup_chaos_sum_eq_ofReal_norm {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    (s : Finset (ChaosIndex p d)) (c : ChaosIndex p d → ℂ) :
    eLpNormEssSup (fun x ↦ ∑ idx ∈ s, c idx * chaosFunction p d idx x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal ‖vilenkinChaosPoly p d s c‖ :=
  (eLpNormEssSup_chaos_sum_eq_vilenkin hp d s c).1.trans
    (eLpNormEssSup_chaos_sum_eq_vilenkin hp d s c).2

/-- Transfer of `L^∞([0, 1))` essential suprema of union chaos polynomials on
`UnionChaosIndex p d` to `VilenkinGroup p` and uniform norms of `vilenkinUnionChaosPoly`. -/
theorem eLpNormEssSup_unionChaos_sum_eq_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    (S : Finset (UnionChaosIndex p d)) (c : UnionChaosIndex p d → ℂ) :
    eLpNormEssSup (fun x ↦ ∑ u ∈ S, c u * unionChaosFunction p d u x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      eLpNormEssSup (fun g ↦ ∑ u ∈ S, c u * vilenkinUnionChaosChar p d u g)
        (vilenkinHaar p) ∧
    eLpNormEssSup (fun g ↦ ∑ u ∈ S, c u * vilenkinUnionChaosChar p d u g) (vilenkinHaar p) =
      ENNReal.ofReal ‖vilenkinUnionChaosPoly p d S c‖ :=
  eLpNormEssSup_inj_walsh_bridge hp (unionPaleyIndex p d) (unionPaleyIndex_injective hp d)
    (unionChaosFunction p d) (fun u _ hx ↦ unionChaosFunction_eq_walsh_unionPaleyIndex hp u hx)
    S c (vilenkinUnionChaosPoly p d S c) (fun g ↦ vilenkinUnionChaosPoly_apply p d S c g)

/-- Identification of the `L^∞([0, 1))` essential supremum of any union chaos polynomial on
`UnionChaosIndex p d` with the uniform norm of `vilenkinUnionChaosPoly p d S c`. -/
theorem eLpNormEssSup_unionChaos_sum_eq_ofReal_norm {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ)
    (S : Finset (UnionChaosIndex p d)) (c : UnionChaosIndex p d → ℂ) :
    eLpNormEssSup (fun x ↦ ∑ u ∈ S, c u * unionChaosFunction p d u x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal ‖vilenkinUnionChaosPoly p d S c‖ :=
  (eLpNormEssSup_unionChaos_sum_eq_vilenkin hp d S c).1.trans
    (eLpNormEssSup_unionChaos_sum_eq_vilenkin hp d S c).2

/-- Nested-sum form of `eLpNormEssSup_unionChaos_sum_eq_ofReal_norm` for sums
`∑ s ∈ Finset.Icc 1 d, ∑ idx ∈ t s, ...`. -/
theorem eLpNormEssSup_unionChaos_nested_sum_eq_ofReal_norm {p : ℕ} [NeZero p] (hp : 1 < p)
    (d : ℕ) (t : (s : ↥(Finset.Icc 1 d)) → Finset (ChaosIndex p s.1))
    (c : (s : ↥(Finset.Icc 1 d)) → ChaosIndex p s.1 → ℂ) :
    eLpNormEssSup
        (fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ idx ∈ t s, c s idx * chaosFunction p s.1 idx x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ENNReal.ofReal ‖vilenkinUnionChaosPoly p d (Finset.univ.sigma t) (fun u ↦ c u.1 u.2)‖ := by
  have hsum :
      (fun x ↦ ∑ s : ↥(Finset.Icc 1 d), ∑ idx ∈ t s, c s idx * chaosFunction p s.1 idx x) =
        fun x ↦ ∑ u ∈ Finset.univ.sigma t,
          (fun u : UnionChaosIndex p d ↦ c u.1 u.2) u * unionChaosFunction p d u x := by
    ext x
    exact Finset.sum_sigma' Finset.univ t fun s idx ↦ c s idx * chaosFunction p s.1 idx x
  rw [hsum]
  exact eLpNormEssSup_unionChaos_sum_eq_ofReal_norm hp d (Finset.univ.sigma t)
    (fun u ↦ c u.1 u.2)

/-- Equivalence of the `(q, C)`-Sidon property between `chaosFunction p d` on `[0, 1)` and
`vilenkinChaosChar p d` on `VilenkinGroup p`. -/
theorem isQSidonSystemWith_chaosFunction_iff_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p)
    {d : ℕ} {q C : ℝ} :
    IsQSidonSystemWith q C (chaosFunction p d) (volume.restrict (Set.Ico (0 : ℝ) 1)) ↔
      IsQSidonSystemWith q C (vilenkinChaosChar p d) (vilenkinHaar p) := by
  simp only [isQSidonSystemWith_def]
  exact forall₂_congr fun s c ↦ by rw [(eLpNormEssSup_chaos_sum_eq_vilenkin hp d s c).1]

/-- Equivalence of the `ℓ_q`-Sidon property between `chaosFunction p d` on `[0, 1)` and
`vilenkinChaosChar p d` on `VilenkinGroup p`. -/
theorem isQSidonSystem_chaosFunction_iff_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p)
    {d : ℕ} {q : ℝ} :
    IsQSidonSystem q (chaosFunction p d) (volume.restrict (Set.Ico (0 : ℝ) 1)) ↔
      IsQSidonSystem q (vilenkinChaosChar p d) (vilenkinHaar p) := by
  simp only [isQSidonSystem_def]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦
    isQSidonSystemWith_chaosFunction_iff_vilenkin hp

/-- Equivalence of the `(q, C)`-Sidon property between `unionChaosFunction p d` on `[0, 1)` and
`vilenkinUnionChaosChar p d` on `VilenkinGroup p`. -/
theorem isQSidonSystemWith_unionChaos_iff_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p)
    {d : ℕ} {q C : ℝ} :
    IsQSidonSystemWith q C (unionChaosFunction p d) (volume.restrict (Set.Ico (0 : ℝ) 1)) ↔
      IsQSidonSystemWith q C (vilenkinUnionChaosChar p d) (vilenkinHaar p) := by
  simp only [isQSidonSystemWith_def]
  exact forall₂_congr fun S c ↦ by rw [(eLpNormEssSup_unionChaos_sum_eq_vilenkin hp d S c).1]

/-- Equivalence of the `ℓ_q`-Sidon property between `unionChaosFunction p d` on `[0, 1)` and
`vilenkinUnionChaosChar p d` on `VilenkinGroup p`. -/
theorem isQSidonSystem_unionChaos_iff_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p)
    {d : ℕ} {q : ℝ} :
    IsQSidonSystem q (unionChaosFunction p d) (volume.restrict (Set.Ico (0 : ℝ) 1)) ↔
      IsQSidonSystem q (vilenkinUnionChaosChar p d) (vilenkinHaar p) := by
  simp only [isQSidonSystem_def]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦
    isQSidonSystemWith_unionChaos_iff_vilenkin hp

end Bridges

/-! ### 6. Non-Vacuity Witness -/

section Witness

/-- Explicit `2`-chaos index in base `3` with frequencies `(0, 1)` and digits `(1, 2)`,
having Paley index `1 * 3^0 + 2 * 3^1 = 7`. -/
def paleyWitnessIdxThreeTwo : ChaosIndex 3 2 :=
  (⟨fun i : Fin 2 ↦ i.1, fun _ _ hab ↦ hab⟩,
    fun i : Fin 2 ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩)

/-- Non-vacuity witness for `p = 3, d = 2`: `paleyIndex 3 2 paleyWitnessIdxThreeTwo = 7`,
`7 ∈ paleyChaosIndices 3 2`, and `(QMC.nonzeroDigitPositions 3 7).card = 2`. -/
theorem paleyChaosIndices_witness_three_two :
    paleyIndex 3 2 paleyWitnessIdxThreeTwo = 7 ∧
      7 ∈ paleyChaosIndices 3 2 ∧
      (QMC.nonzeroDigitPositions 3 7).card = 2 := by
  have hval : paleyIndex 3 2 paleyWitnessIdxThreeTwo = 7 := by
    rw [paleyIndex_def, Fin.sum_univ_two]
    decide
  have hmem : 7 ∈ paleyChaosIndices 3 2 := ⟨paleyWitnessIdxThreeTwo, hval⟩
  have hcard : (QMC.nonzeroDigitPositions 3 7).card = 2 :=
    (mem_paleyChaosIndices_iff (by decide : 1 < 3)).mp hmem
  exact ⟨hval, hmem, hcard⟩

end Witness

end Papers.arxiv_2604_27181
