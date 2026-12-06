module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "From Matrices to
   Morphisms II: Examples of Computational Categories in MATLAB and Octave", arXiv:2609.04982,
   https://arxiv.org/abs/2609.04982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A Boolean Algebra on the Dyadic Interval

This module formalizes Appendix C ("A Boolean Algebra on the Dyadic Interval") of
Nelson Martins-Ferreira, *From Matrices to Morphisms II: Examples of Computational Categories in
MATLAB and Octave* (`arXiv:2609.04982v1`), together with the binary expansion discussion in the
introduction.

## Main declarations

- `Papers.arxiv_2609_04982.dyadicSharpAt`, `Papers.arxiv_2609_04982.dyadicSharp`:
  the quantization map $x \mapsto \lfloor (x - 1/2) \cdot 2^s \rfloor$ and the paper's
  $s = 53$ map $x^\sharp = \lfloor (x - 1/2) \cdot 2^{53} \rfloor$.
- `Papers.arxiv_2609_04982.dyadicSharp_lt_two_pow_52`,
  `Papers.arxiv_2609_04982.not_surjOn_dyadicSharp_Ico`: sharp range bound showing that
  $x^\sharp < 2^{52}$ for every $x \in [1/2, 1)$, so $x^\sharp$ does not attain $2^{52}, \dots,
  2^{53} - 1$ on $[1/2, 1)$.
- `Papers.arxiv_2609_04982.rawMeet`, `rawJoin`, `rawCompl`, `rawCompl52`: the paper's raw
  bitwise meet, join, 53-bit complement, and repaired 52-bit complement formulas on $\mathbb{R}$.
- `Papers.arxiv_2609_04982.not_injOn_dyadicSharp_Ico`,
  `Papers.arxiv_2609_04982.exists_rawMeet_self_ne`,
  `Papers.arxiv_2609_04982.not_booleanAlgebra_Ico_rawMeet`,
  `Papers.arxiv_2609_04982.rawCompl_half_not_mem_Ico`: disproofs showing that the full real
  interval $[1/2, 1)$ fails injectivity of $x^\sharp$, idempotence of `rawMeet`, and closure under
  the 53-bit complement `rawCompl`.
- `Papers.arxiv_2609_04982.DyadicGrid`: the repaired $b$-bit dyadic grid
  $\{1/2 + k / 2^s \mid k \in \{0, \dots, 2^b - 1\}\}$ equipped with its canonical
  `BooleanAlgebra` structure, `Fintype` instance of cardinality $2^b$, order isomorphism
  `dyadicGridOrderIsoFunBool` with $\mathrm{Fin}\, b \to \mathrm{Bool}$, and exact agreement of
  $\sqcap$, $\sqcup$, and $(\cdot)^c$ with `bitand`, `bitor`, and `bitcmp(·, b)`.
- `Papers.arxiv_2609_04982.DyadicHalfUnit` (`DyadicGrid 52 53`, exact IEEE 754 52-bit grid in
  $[1/2, 1)$ under `dyadicSharp`), `DyadicGrid53` (`DyadicGrid 53 53`, 53-bit grid in $[1/2, 3/2)$
  matching `dyadicSharp` and `bitcmp(·, 53)`), and `DyadicHalfUnit53` (`DyadicGrid 53 54`, 53-bit
  grid in $[1/2, 1)$ under step $2^{-54}$).
- `Papers.arxiv_2609_04982.summable_binary_expansion_half`,
  `Papers.arxiv_2609_04982.binary_expansion_half_eq_tsum`: the binary expansion identity
  $1/2 = \sum_{n=0}^{\infty} (1/2)^{n+2}$ ($0.1000\cdots = 0.0111\cdots$).

## Source correspondence

- `matrix2morphismII.tex`, lines 178–180 (introduction) and
  Appendix C ("A Boolean Algebra on the Dyadic Interval", lines 2270–2361).

## Formalization notes

Appendix C contains two closely related discrepancies on the literal real interval $[0.5, 1)$:
1. The quantization map $x \mapsto x^\sharp = \lfloor (x - 0.5) \cdot 2^{53} \rfloor$ is not
   injective on $[0.5, 1)$ (for instance, $1/2$ and $1/2 + 2^{-54}$ both map to $0$), so
   idempotence $x \wedge x = x$ fails on non-grid points.
2. For $x \in [0.5, 1)$, one has $0 \le (x - 0.5) \cdot 2^{53} < 2^{52}$ rather than $2^{53}$,
   matching the 52-bit IEEE 754 double mantissa on $[0.5, 1)$. Consequently, the 53-bit complement
   $0.5 + \mathrm{bitcmp}(x^\sharp, 53) / 2^{53}$ maps $x = 0.5 \in [0.5, 1)$ to
   $3/2 - 2^{-53} \notin [0.5, 1)$.

Both discrepancies are repaired by `DyadicGrid bits scale`, yielding the 52-bit IEEE 754 Boolean
algebra `DyadicHalfUnit` inside $[1/2, 1)$ with `dyadicSharp`, the 53-bit Boolean algebra
`DyadicGrid53` inside $[1/2, 3/2)$ with `dyadicSharp` and `bitcmp(·, 53)`, and the 53-bit Boolean
algebra `DyadicHalfUnit53` inside $[1/2, 1)$ with step size $2^{-54}$.
-/

public section

namespace Papers.arxiv_2609_04982

/-! ### The dyadic quantization map `dyadicSharp` -/

/-- General dyadic quantization map $x \mapsto \lfloor (x - 1/2) \cdot 2^s \rfloor$ at scale
$s \in \mathbb{N}$. -/
noncomputable def dyadicSharpAt (scale : ℕ) (x : ℝ) : ℕ :=
  Int.toNat ⌊(x - 1 / 2) * (2 ^ scale : ℝ)⌋

/-- Definitional equation for `dyadicSharpAt`. -/
lemma dyadicSharpAt_def (scale : ℕ) (x : ℝ) :
    dyadicSharpAt scale x = Int.toNat ⌊(x - 1 / 2) * (2 ^ scale : ℝ)⌋ := by
  rfl

/-- The paper's 53-bit-scaled quantization map
$x^\sharp = \lfloor (x - 1/2) \cdot 2^{53} \rfloor$. -/
noncomputable def dyadicSharp (x : ℝ) : ℕ :=
  dyadicSharpAt 53 x

/-- Definitional equation for `dyadicSharp`. -/
lemma dyadicSharp_def (x : ℝ) :
    dyadicSharp x = Int.toNat ⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ := by
  rfl

/-- Evaluating `dyadicSharpAt scale` at any grid point `1/2 + k / 2^scale` recovers `k`. -/
theorem dyadicSharpAt_grid (scale k : ℕ) :
    dyadicSharpAt scale (1 / 2 + (k : ℝ) / (2 ^ scale : ℝ)) = k := by
  rw [dyadicSharpAt_def]
  have hpow : (2 ^ scale : ℝ) ≠ 0 := by positivity
  have hcalc : (1 / 2 + (k : ℝ) / (2 ^ scale : ℝ) - 1 / 2) * (2 ^ scale : ℝ) = ((k : ℤ) : ℝ) := by
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hpow]
    norm_cast
  rw [hcalc, Int.floor_intCast, Int.toNat_natCast]

/-- Evaluating `dyadicSharp` at a grid point `1/2 + k / 2^53` recovers `k`. -/
theorem dyadicSharp_mk (k : Fin (2 ^ 53)) :
    dyadicSharp (1 / 2 + (k : ℝ) / (2 ^ 53 : ℝ)) = k.1 :=
  dyadicSharpAt_grid 53 k.1

/-- For `x ∈ [1/2, 1)`, the scaled offset `(x - 1/2) * 2 ^ 53` is nonnegative. -/
lemma scaled_nonneg_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 ≤ (x - 1 / 2) * (2 ^ 53 : ℝ) := by
  have h1 : 0 ≤ x - 1 / 2 := sub_nonneg.mpr hx.1
  positivity

/-- For `x ∈ [1/2, 1)`, the scaled offset `(x - 1/2) * 2 ^ 53` is strictly less than `2 ^ 52`. -/
lemma scaled_lt_two_pow_52_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (x - 1 / 2) * (2 ^ 53 : ℝ) < (2 ^ 52 : ℝ) := by
  have h1 : x - 1 / 2 < 1 / 2 := by linarith [hx.2]
  have hpow : (0 : ℝ) < (2 ^ 53 : ℝ) := by positivity
  have h2 : (1 / 2 : ℝ) * (2 ^ 53 : ℝ) = (2 ^ 52 : ℝ) := by norm_num
  nlinarith

/-- For `x ∈ [1/2, 1)`, the scaled offset `(x - 1/2) * 2 ^ 53` is strictly less than `2 ^ 53`. -/
lemma scaled_lt_two_pow_53_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (x - 1 / 2) * (2 ^ 53 : ℝ) < (2 ^ 53 : ℝ) := by
  have hlt := scaled_lt_two_pow_52_of_mem_Ico hx
  have h52 : (2 ^ 52 : ℝ) < (2 ^ 53 : ℝ) := by norm_num
  linarith

/-- For `x ∈ [1/2, 1)`, the integer cast of `dyadicSharp x` equals
`⌊(x - 1/2) * 2 ^ 53⌋`. -/
theorem dyadicSharp_eq_floor_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (dyadicSharp x : ℤ) = ⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ := by
  rw [dyadicSharp_def]
  exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (scaled_nonneg_of_mem_Ico hx))

/-- Sharp range bound: every `x ∈ [1/2, 1)` satisfies `dyadicSharp x < 2 ^ 52`, matching the
52-bit IEEE 754 double mantissa on `[1/2, 1)`. -/
theorem dyadicSharp_lt_two_pow_52 {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    dyadicSharp x < 2 ^ 52 := by
  have hfloor : ⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ < ((2 ^ 52 : ℕ) : ℤ) := by
    rw [Int.floor_lt, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact scaled_lt_two_pow_52_of_mem_Ico hx
  have hcast : (dyadicSharp x : ℤ) < ((2 ^ 52 : ℕ) : ℤ) := by
    rw [dyadicSharp_eq_floor_of_mem_Ico hx]
    exact hfloor
  exact Int.ofNat_lt.mp hcast

/-- Consequence of the sharp range bound: every `x ∈ [1/2, 1)` satisfies
`dyadicSharp x < 2 ^ 53`. -/
theorem dyadicSharp_lt_two_pow_53 {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    dyadicSharp x < 2 ^ 53 :=
  lt_trans (dyadicSharp_lt_two_pow_52 hx) (by norm_num)

/-- Disproof of surjectivity onto `{0, ..., 2 ^ 53 - 1}`: `2 ^ 52` is never attained by
`dyadicSharp` on `[1/2, 1)`. -/
theorem not_surjOn_dyadicSharp_Ico :
    ¬ ∃ x ∈ Set.Ico (1 / 2 : ℝ) 1, dyadicSharp x = 2 ^ 52 := by
  rintro ⟨x, hx, hEq⟩
  exact Nat.lt_irrefl (2 ^ 52) (hEq ▸ dyadicSharp_lt_two_pow_52 hx)

/-! ### Raw interval operations and counterexamples on [1/2, 1) -/

/-- The paper's raw bitwise meet on $\mathbb{R}$:
$x \wedge y = 1/2 + \mathrm{bitand}(x^\sharp, y^\sharp) / 2^{53}$. -/
noncomputable def rawMeet (x y : ℝ) : ℝ :=
  1 / 2 + ((dyadicSharp x &&& dyadicSharp y : ℕ) : ℝ) / (2 ^ 53 : ℝ)

/-- Definitional equation for `rawMeet`. -/
lemma rawMeet_def (x y : ℝ) :
    rawMeet x y = 1 / 2 + ((dyadicSharp x &&& dyadicSharp y : ℕ) : ℝ) / (2 ^ 53 : ℝ) := by
  rfl

/-- The paper's raw bitwise join on $\mathbb{R}$:
$x \vee y = 1/2 + \mathrm{bitor}(x^\sharp, y^\sharp) / 2^{53}$. -/
noncomputable def rawJoin (x y : ℝ) : ℝ :=
  1 / 2 + ((dyadicSharp x ||| dyadicSharp y : ℕ) : ℝ) / (2 ^ 53 : ℝ)

/-- Definitional equation for `rawJoin`. -/
lemma rawJoin_def (x y : ℝ) :
    rawJoin x y = 1 / 2 + ((dyadicSharp x ||| dyadicSharp y : ℕ) : ℝ) / (2 ^ 53 : ℝ) := by
  rfl

/-- The paper's raw 53-bit complement on $\mathbb{R}$:
$\neg x = 1/2 + \mathrm{bitcmp}(x^\sharp, 53) / 2^{53} = 1/2 + (2^{53} - 1 - x^\sharp) / 2^{53}$. -/
noncomputable def rawCompl (x : ℝ) : ℝ :=
  1 / 2 + ((2 ^ 53 - 1 - dyadicSharp x : ℕ) : ℝ) / (2 ^ 53 : ℝ)

/-- Definitional equation for `rawCompl`. -/
lemma rawCompl_def (x : ℝ) :
    rawCompl x = 1 / 2 + ((2 ^ 53 - 1 - dyadicSharp x : ℕ) : ℝ) / (2 ^ 53 : ℝ) := by
  rfl

/-- The repaired 52-bit complement on `[1/2, 1)`:
$1/2 + (2^{52} - 1 - x^\sharp) / 2^{53}$. -/
noncomputable def rawCompl52 (x : ℝ) : ℝ :=
  1 / 2 + ((2 ^ 52 - 1 - dyadicSharp x : ℕ) : ℝ) / (2 ^ 53 : ℝ)

/-- Definitional equation for `rawCompl52`. -/
lemma rawCompl52_def (x : ℝ) :
    rawCompl52 x = 1 / 2 + ((2 ^ 52 - 1 - dyadicSharp x : ℕ) : ℝ) / (2 ^ 53 : ℝ) := by
  rfl

/-- `dyadicSharp (1 / 2) = 0`. -/
lemma dyadicSharp_half : dyadicSharp (1 / 2 : ℝ) = 0 := by
  have h := dyadicSharpAt_grid 53 0
  simpa [dyadicSharp] using h

/-- `dyadicSharp (1 / 2 + 2 ^ (-54 : ℤ)) = 0`. -/
lemma dyadicSharp_half_add_inv_two_pow_54 :
    dyadicSharp (1 / 2 + (2 : ℝ) ^ (-54 : ℤ)) = 0 := by
  rw [dyadicSharp_def]
  have hcalc : (1 / 2 + (2 : ℝ) ^ (-54 : ℤ) - 1 / 2) * (2 ^ 53 : ℝ) = 1 / 2 := by
    norm_num
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hcalc, hfloor]
  rfl

private lemma half_mem_Ico : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  constructor <;> norm_num

private lemma half_add_inv_two_pow_54_mem_Ico :
    (1 / 2 + (2 : ℝ) ^ (-54 : ℤ)) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  constructor <;> norm_num

private lemma half_add_div_two_pow_53_mem_Ico {k : ℕ} (hk : k < 2 ^ 52) :
    1 / 2 + (k : ℝ) / (2 ^ 53 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hreal : (k : ℝ) < (2 ^ 52 : ℝ) := by exact_mod_cast hk
  have hdiv_nonneg : 0 ≤ (k : ℝ) / (2 ^ 53 : ℝ) := by positivity
  have hpow : (0 : ℝ) < (2 ^ 53 : ℝ) := by positivity
  have h52 : (1 / 2 : ℝ) * (2 ^ 53 : ℝ) = (2 ^ 52 : ℝ) := by norm_num
  have hdiv_lt : (k : ℝ) / (2 ^ 53 : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hpow, h52]
    exact hreal
  exact ⟨by linarith, by linarith⟩

/-- `dyadicSharp` is not injective on `Set.Ico (1 / 2 : ℝ) 1`, because `1/2` and
`1/2 + 2 ^ (-54 : ℤ)` both lie in `[1/2, 1)` and map to `0`. -/
theorem not_injOn_dyadicSharp_Ico :
    ¬ Set.InjOn dyadicSharp (Set.Ico (1 / 2 : ℝ) 1) := by
  intro hInj
  have hEq : (1 / 2 : ℝ) = 1 / 2 + (2 : ℝ) ^ (-54 : ℤ) :=
    hInj half_mem_Ico half_add_inv_two_pow_54_mem_Ico
      (by rw [dyadicSharp_half, dyadicSharp_half_add_inv_two_pow_54])
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-54 : ℤ) := by positivity
  linarith

/-- Idempotence of `rawMeet` fails on `Set.Ico (1 / 2 : ℝ) 1`. -/
theorem exists_rawMeet_self_ne :
    ∃ x ∈ Set.Ico (1 / 2 : ℝ) 1, rawMeet x x ≠ x := by
  refine ⟨1 / 2 + (2 : ℝ) ^ (-54 : ℤ), half_add_inv_two_pow_54_mem_Ico, ?_⟩
  rw [rawMeet_def, dyadicSharp_half_add_inv_two_pow_54]
  norm_num

/-- Idempotence of `rawJoin` fails on `Set.Ico (1 / 2 : ℝ) 1`. -/
theorem exists_rawJoin_self_ne :
    ∃ x ∈ Set.Ico (1 / 2 : ℝ) 1, rawJoin x x ≠ x := by
  refine ⟨1 / 2 + (2 : ℝ) ^ (-54 : ℤ), half_add_inv_two_pow_54_mem_Ico, ?_⟩
  rw [rawJoin_def, dyadicSharp_half_add_inv_two_pow_54]
  norm_num

/-- No `BooleanAlgebra` structure on the full real interval `Set.Ico (1 / 2 : ℝ) 1` can have
`rawMeet` as its meet operation. -/
theorem not_booleanAlgebra_Ico_rawMeet :
    ¬ ∃ (inst : BooleanAlgebra (Set.Ico (1 / 2 : ℝ) 1)),
      ∀ x y : Set.Ico (1 / 2 : ℝ) 1,
        ((@Min.min _ inst.toMin x y : Set.Ico (1 / 2 : ℝ) 1) : ℝ) = rawMeet x.1 y.1 := by
  rintro ⟨inst, hMeet⟩
  obtain ⟨x, hx, hne⟩ := exists_rawMeet_self_ne
  have hIdem : @Min.min _ inst.toMin ⟨x, hx⟩ ⟨x, hx⟩ = ⟨x, hx⟩ :=
    @inf_idem _ inst.toSemilatticeInf ⟨x, hx⟩
  have hVal : ((@Min.min _ inst.toMin ⟨x, hx⟩ ⟨x, hx⟩ : Set.Ico (1 / 2 : ℝ) 1) : ℝ) = x :=
    congrArg Subtype.val hIdem
  exact hne ((hMeet ⟨x, hx⟩ ⟨x, hx⟩).symm.trans hVal)

/-- The paper's 53-bit complement `rawCompl` does not preserve `[1/2, 1)`:
`rawCompl (1 / 2) = 3 / 2 - 1 / 2 ^ 53 ∉ [1/2, 1)`. -/
theorem rawCompl_half_not_mem_Ico :
    rawCompl (1 / 2 : ℝ) ∉ Set.Ico (1 / 2 : ℝ) 1 := by
  rw [rawCompl_def, dyadicSharp_half]
  intro hmem
  have hlt : 1 / 2 + ((2 ^ 53 - 1 - 0 : ℕ) : ℝ) / (2 ^ 53 : ℝ) < 1 := hmem.2
  norm_num at hlt

/-- `rawMeet` preserves `[1/2, 1)`. -/
theorem rawMeet_mem_Ico {x y : ℝ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) (hy : y ∈ Set.Ico (1 / 2 : ℝ) 1) :
    rawMeet x y ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  rw [rawMeet_def]
  have hmax : max (dyadicSharp x) (dyadicSharp y) < 2 ^ 52 :=
    max_lt (dyadicSharp_lt_two_pow_52 hx) (dyadicSharp_lt_two_pow_52 hy)
  exact half_add_div_two_pow_53_mem_Ico
    (lt_of_le_of_lt (Nat.and_le_left.trans (le_max_left _ _)) hmax)

/-- `rawJoin` preserves `[1/2, 1)`. -/
theorem rawJoin_mem_Ico {x y : ℝ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) (hy : y ∈ Set.Ico (1 / 2 : ℝ) 1) :
    rawJoin x y ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  rw [rawJoin_def]
  exact half_add_div_two_pow_53_mem_Ico
    (Nat.or_lt_two_pow (dyadicSharp_lt_two_pow_52 hx) (dyadicSharp_lt_two_pow_52 hy))

/-- The 52-bit complement `rawCompl52` preserves `[1/2, 1)`. -/
theorem rawCompl52_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    rawCompl52 x ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hle : dyadicSharp x ≤ 2 ^ 52 - 1 :=
    Nat.le_sub_one_of_lt (dyadicSharp_lt_two_pow_52 hx)
  have hsharp_real : (dyadicSharp x : ℝ) = (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ) := by
    rw [← Int.cast_natCast (dyadicSharp x), dyadicSharp_eq_floor_of_mem_Ico hx]
  have hfloor_nonneg : (0 : ℝ) ≤ (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (scaled_nonneg_of_mem_Ico hx)
  have hfloor_le : (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ) ≤ ((2 ^ 52 - 1 : ℕ) : ℝ) := by
    rw [← hsharp_real]
    exact Nat.cast_le.mpr hle
  rw [rawCompl52_def, Nat.cast_sub hle, hsharp_real]
  have hpow : (0 : ℝ) < (2 ^ 53 : ℝ) := by positivity
  have h52 : ((2 ^ 52 - 1 : ℕ) : ℝ) < (2 ^ 52 : ℝ) := by norm_num
  have hhalf : (2 ^ 52 : ℝ) / (2 ^ 53 : ℝ) = 1 / 2 := by norm_num
  have hnum_nonneg : 0 ≤ ((2 ^ 52 - 1 : ℕ) : ℝ) - (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ) :=
    sub_nonneg.mpr hfloor_le
  have hnum_lt :
      ((2 ^ 52 - 1 : ℕ) : ℝ) - (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ) < (2 ^ 52 : ℝ) := by
    linarith
  have hdiv_nonneg :
      0 ≤ (((2 ^ 52 - 1 : ℕ) : ℝ) - (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ)) / (2 ^ 53 : ℝ) :=
    div_nonneg hnum_nonneg hpow.le
  have hdiv_lt :
      (((2 ^ 52 - 1 : ℕ) : ℝ) - (⌊(x - 1 / 2) * (2 ^ 53 : ℝ)⌋ : ℝ)) / (2 ^ 53 : ℝ) < 1 / 2 :=
    (div_lt_div_of_pos_right hnum_lt hpow).trans_eq hhalf
  exact ⟨by linarith, by linarith⟩

/-! ### Repaired finite dyadic grid Boolean algebras `DyadicGrid` -/

/-- The `bits`-bit dyadic grid $\{1/2 + k / 2^{\mathrm{scale}} \mid k \in \{0, \dots,
2^{\mathrm{bits}} - 1\}\}$ inside $\mathbb{R}$. -/
@[ext]
structure DyadicGrid (bits scale : ℕ) where
  /-- The underlying real coordinate. -/
  val : ℝ
  /-- Witness that `val = 1/2 + k / 2 ^ scale` for some `k : Fin (2 ^ bits)`. -/
  property : ∃ k : Fin (2 ^ bits), val = 1 / 2 + (k : ℝ) / (2 ^ scale : ℝ)

/-- Construct an element of `DyadicGrid bits scale` from its integer index `k : Fin (2 ^ bits)`. -/
noncomputable def DyadicGrid.ofFin {bits scale : ℕ} (k : Fin (2 ^ bits)) :
    DyadicGrid bits scale :=
  ⟨1 / 2 + (k : ℝ) / (2 ^ scale : ℝ), ⟨k, rfl⟩⟩

/-- Coordinate of `DyadicGrid.ofFin k`. -/
@[simp]
lemma DyadicGrid.ofFin_val {bits scale : ℕ} (k : Fin (2 ^ bits)) :
    (DyadicGrid.ofFin (scale := scale) k).val = 1 / 2 + (k : ℝ) / (2 ^ scale : ℝ) := by
  rfl

/-- Every point of `DyadicGrid bits scale` lies in the half-open interval
`[1/2, 1/2 + 2^bits / 2^scale)`. -/
theorem DyadicGrid.mem_Ico {bits scale : ℕ} (x : DyadicGrid bits scale) :
    x.val ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + (2 ^ bits : ℝ) / (2 ^ scale : ℝ)) := by
  obtain ⟨k, hk⟩ := x.property
  rw [hk]
  have hpow : (0 : ℝ) < (2 ^ scale : ℝ) := by positivity
  have hk_lt : (k : ℝ) < (2 ^ bits : ℝ) := by exact_mod_cast k.isLt
  have hdiv_nonneg : 0 ≤ (k : ℝ) / (2 ^ scale : ℝ) := by positivity
  have hdiv_lt : (k : ℝ) / (2 ^ scale : ℝ) < (2 ^ bits : ℝ) / (2 ^ scale : ℝ) :=
    div_lt_div_of_pos_right hk_lt hpow
  exact ⟨by linarith, by linarith⟩

/-- Quantizing any point of `DyadicGrid bits scale` at scale `scale` stays below `2 ^ bits`. -/
theorem dyadicSharpAt_lt_of_dyadicGrid {bits scale : ℕ} (x : DyadicGrid bits scale) :
    dyadicSharpAt scale x.val < 2 ^ bits := by
  obtain ⟨k, hk⟩ := x.property
  rw [hk, dyadicSharpAt_grid]
  exact k.isLt

/-- Reconstructing `x.val` from `dyadicSharpAt scale x.val` on `DyadicGrid bits scale`. -/
theorem DyadicGrid.val_eq {bits scale : ℕ} (x : DyadicGrid bits scale) :
    x.val = 1 / 2 + (dyadicSharpAt scale x.val : ℝ) / (2 ^ scale : ℝ) := by
  obtain ⟨k, hk⟩ := x.property
  rw [hk, dyadicSharpAt_grid]

/-- `dyadicSharpAt scale` applied to `DyadicGrid.ofFin k` recovers `k.1`. -/
theorem dyadicSharpAt_ofFin {bits scale : ℕ} (k : Fin (2 ^ bits)) :
    dyadicSharpAt scale (DyadicGrid.ofFin (scale := scale) k).val = k.1 :=
  dyadicSharpAt_grid scale k.1

/-- Canonical bijection between `DyadicGrid bits scale` and `Fin (2 ^ bits)`. -/
noncomputable def dyadicGridEquivFin (bits scale : ℕ) :
    DyadicGrid bits scale ≃ Fin (2 ^ bits) where
  toFun x := ⟨dyadicSharpAt scale x.val, dyadicSharpAt_lt_of_dyadicGrid x⟩
  invFun k := DyadicGrid.ofFin k
  left_inv x := by
    apply DyadicGrid.ext
    simpa [DyadicGrid.ofFin_val] using x.val_eq.symm
  right_inv k := by
    ext
    exact dyadicSharpAt_ofFin k

/-- The underlying natural number of `dyadicGridEquivFin bits scale x` is
`dyadicSharpAt scale x.val`. -/
@[simp]
lemma dyadicGridEquivFin_apply_val {bits scale : ℕ} (x : DyadicGrid bits scale) :
    (dyadicGridEquivFin bits scale x).1 = dyadicSharpAt scale x.val := by rfl

/-- Inverse evaluation of `dyadicGridEquivFin`. -/
@[simp]
lemma dyadicGridEquivFin_symm_apply {bits scale : ℕ} (k : Fin (2 ^ bits)) :
    (dyadicGridEquivFin bits scale).symm k = DyadicGrid.ofFin k := by
  rfl

/-- Canonical bijection between `DyadicGrid bits scale` and `BitVec bits`. -/
noncomputable def dyadicGridEquivBitVec (bits scale : ℕ) :
    DyadicGrid bits scale ≃ BitVec bits :=
  (dyadicGridEquivFin bits scale).trans BitVec.equivFin.symm.toEquiv

/-- Evaluating `dyadicGridEquivBitVec` yields `BitVec.ofNat bits (dyadicSharpAt scale x.val)`. -/
@[simp]
lemma dyadicGridEquivBitVec_apply {bits scale : ℕ} (x : DyadicGrid bits scale) :
    dyadicGridEquivBitVec bits scale x = BitVec.ofNat bits (dyadicSharpAt scale x.val) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := dyadicSharpAt_lt_of_dyadicGrid x
  simp [dyadicGridEquivBitVec, BitVec.equivFin, Nat.mod_eq_of_lt hlt]

/-- Inverse of `dyadicGridEquivBitVec` maps a bitvector `b` to `1/2 + b.toNat / 2^scale`. -/
@[simp]
lemma dyadicGridEquivBitVec_symm_val {bits scale : ℕ} (b : BitVec bits) :
    ((dyadicGridEquivBitVec bits scale).symm b).val =
      1 / 2 + (b.toNat : ℝ) / (2 ^ scale : ℝ) := by
  simp [dyadicGridEquivBitVec, BitVec.equivFin]

private def bitVecEquivFunBool (n : ℕ) : BitVec n ≃ (Fin n → Bool) where
  toFun x i := x[i.1]
  invFun f := (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
  left_inv x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_cast]
    rw [← BitVec.getLsbD_eq_getElem (by simpa using hi), BitVec.getLsbD_ofBoolListLE]
    simp [hi]
  right_inv f := by
    ext i
    simp only [BitVec.getElem_cast]
    rw [← BitVec.getLsbD_eq_getElem (by simp), BitVec.getLsbD_ofBoolListLE]
    simp

private lemma bitVecEquivFunBool_apply (n : ℕ) (x : BitVec n) (i : Fin n) :
    bitVecEquivFunBool n x i = x[i.1] :=
  rfl

/-- Canonical bijection between `DyadicGrid bits scale` and `Fin bits → Bool`. -/
noncomputable def dyadicGridEquivFunBool (bits scale : ℕ) :
    DyadicGrid bits scale ≃ (Fin bits → Bool) :=
  (dyadicGridEquivBitVec bits scale).trans (bitVecEquivFunBool bits)

/-- Pointwise bit evaluation of `dyadicGridEquivFunBool`. -/
@[simp]
lemma dyadicGridEquivFunBool_apply {bits scale : ℕ} (x : DyadicGrid bits scale) (i : Fin bits) :
    dyadicGridEquivFunBool bits scale x i = Nat.testBit (dyadicSharpAt scale x.val) i.1 := by
  rw [dyadicGridEquivFunBool, Equiv.trans_apply, dyadicGridEquivBitVec_apply,
    bitVecEquivFunBool_apply, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (dyadicSharpAt_lt_of_dyadicGrid x)]

/-- Canonical `BooleanAlgebra` structure on `DyadicGrid bits scale`, transferred from
`Fin bits → Bool` along `dyadicGridEquivFunBool`. -/
noncomputable instance instBooleanAlgebraDyadicGrid (bits scale : ℕ) :
    BooleanAlgebra (DyadicGrid bits scale) :=
  (dyadicGridEquivFunBool bits scale).booleanAlgebra

/-- Canonical `Fintype` instance on `DyadicGrid bits scale`. -/
noncomputable instance instFintypeDyadicGrid (bits scale : ℕ) :
    Fintype (DyadicGrid bits scale) :=
  Fintype.ofEquiv (Fin (2 ^ bits)) (dyadicGridEquivFin bits scale).symm

/-- Cardinality of `DyadicGrid bits scale` is `2 ^ bits`. -/
theorem card_dyadicGrid (bits scale : ℕ) :
    Fintype.card (DyadicGrid bits scale) = 2 ^ bits := by
  rw [Fintype.card_congr (dyadicGridEquivFin bits scale), Fintype.card_fin]

/-- Canonical order isomorphism between `DyadicGrid bits scale` and `Fin bits → Bool`. -/
noncomputable def dyadicGridOrderIsoFunBool (bits scale : ℕ) :
    DyadicGrid bits scale ≃o (Fin bits → Bool) where
  toEquiv := dyadicGridEquivFunBool bits scale
  map_rel_iff' := by
    intro a b
    rfl

/-- Applying `dyadicGridOrderIsoFunBool` agrees with `dyadicGridEquivFunBool`. -/
@[simp]
lemma dyadicGridOrderIsoFunBool_apply {bits scale : ℕ} (x : DyadicGrid bits scale) :
    dyadicGridOrderIsoFunBool bits scale x = dyadicGridEquivFunBool bits scale x := by rfl

private lemma dyadicGrid_val_of_equiv_eq {bits scale : ℕ} (a : DyadicGrid bits scale)
    (b : BitVec bits)
    (h : dyadicGridEquivFunBool bits scale a = bitVecEquivFunBool bits b) :
    a.val = 1 / 2 + (b.toNat : ℝ) / (2 ^ scale : ℝ) := by
  have ha : a = (dyadicGridEquivBitVec bits scale).symm b := by
    apply (dyadicGridEquivFunBool bits scale).injective
    simpa [dyadicGridEquivFunBool] using h
  rw [ha, dyadicGridEquivBitVec_symm_val]

/-- Meet on `DyadicGrid bits scale` agrees exactly with bitwise `&&&` on `dyadicSharpAt scale`. -/
theorem dyadicGrid_inf_val {bits scale : ℕ} (x y : DyadicGrid bits scale) :
    (x ⊓ y).val =
      1 / 2 + ((dyadicSharpAt scale x.val &&& dyadicSharpAt scale y.val : ℕ) : ℝ) /
        (2 ^ scale : ℝ) := by
  have hbx : dyadicSharpAt scale x.val < 2 ^ bits := dyadicSharpAt_lt_of_dyadicGrid x
  have hby : dyadicSharpAt scale y.val < 2 ^ bits := dyadicSharpAt_lt_of_dyadicGrid y
  have hEq : dyadicGridEquivFunBool bits scale (x ⊓ y) =
      bitVecEquivFunBool bits
        (dyadicGridEquivBitVec bits scale x &&& dyadicGridEquivBitVec bits scale y) := by
    change (dyadicGridEquivFunBool bits scale)
        ((dyadicGridEquivFunBool bits scale).symm
          (dyadicGridEquivFunBool bits scale x ⊓ dyadicGridEquivFunBool bits scale y)) = _
    rw [Equiv.apply_symm_apply]
    ext i
    simp [dyadicGridEquivFunBool, bitVecEquivFunBool_apply]
  rw [dyadicGrid_val_of_equiv_eq _ _ hEq, dyadicGridEquivBitVec_apply,
    dyadicGridEquivBitVec_apply, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbx, Nat.mod_eq_of_lt hby]

/-- Join on `DyadicGrid bits scale` agrees exactly with bitwise `|||` on `dyadicSharpAt scale`. -/
theorem dyadicGrid_sup_val {bits scale : ℕ} (x y : DyadicGrid bits scale) :
    (x ⊔ y).val =
      1 / 2 + ((dyadicSharpAt scale x.val ||| dyadicSharpAt scale y.val : ℕ) : ℝ) /
        (2 ^ scale : ℝ) := by
  have hbx : dyadicSharpAt scale x.val < 2 ^ bits := dyadicSharpAt_lt_of_dyadicGrid x
  have hby : dyadicSharpAt scale y.val < 2 ^ bits := dyadicSharpAt_lt_of_dyadicGrid y
  have hEq : dyadicGridEquivFunBool bits scale (x ⊔ y) =
      bitVecEquivFunBool bits
        (dyadicGridEquivBitVec bits scale x ||| dyadicGridEquivBitVec bits scale y) := by
    change (dyadicGridEquivFunBool bits scale)
        ((dyadicGridEquivFunBool bits scale).symm
          (dyadicGridEquivFunBool bits scale x ⊔ dyadicGridEquivFunBool bits scale y)) = _
    rw [Equiv.apply_symm_apply]
    ext i
    simp [dyadicGridEquivFunBool, bitVecEquivFunBool_apply]
  rw [dyadicGrid_val_of_equiv_eq _ _ hEq, dyadicGridEquivBitVec_apply,
    dyadicGridEquivBitVec_apply, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbx, Nat.mod_eq_of_lt hby]

/-- Complement on `DyadicGrid bits scale` agrees exactly with `BitVec.not` (`bitcmp(·, bits)`). -/
theorem dyadicGrid_compl_val_eq_bitVecNot {bits scale : ℕ} (x : DyadicGrid bits scale) :
    (xᶜ).val =
      1 / 2 + ((~~~ BitVec.ofNat bits (dyadicSharpAt scale x.val)).toNat : ℝ) /
        (2 ^ scale : ℝ) := by
  have hEq : dyadicGridEquivFunBool bits scale xᶜ =
      bitVecEquivFunBool bits (~~~ dyadicGridEquivBitVec bits scale x) := by
    change (dyadicGridEquivFunBool bits scale)
        ((dyadicGridEquivFunBool bits scale).symm
          (dyadicGridEquivFunBool bits scale x)ᶜ) = _
    rw [Equiv.apply_symm_apply]
    ext i
    simp [dyadicGridEquivFunBool, bitVecEquivFunBool_apply]
  rw [dyadicGrid_val_of_equiv_eq _ _ hEq, dyadicGridEquivBitVec_apply]

/-- Complement on `DyadicGrid bits scale` equals
`1/2 + (2^bits - 1 - dyadicSharpAt scale x.val) / 2^scale`. -/
theorem dyadicGrid_compl_val {bits scale : ℕ} (x : DyadicGrid bits scale) :
    (xᶜ).val =
      1 / 2 + ((2 ^ bits - 1 - dyadicSharpAt scale x.val : ℕ) : ℝ) / (2 ^ scale : ℝ) := by
  rw [dyadicGrid_compl_val_eq_bitVecNot]
  have hlt : dyadicSharpAt scale x.val < 2 ^ bits := dyadicSharpAt_lt_of_dyadicGrid x
  rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Bottom element of `DyadicGrid bits scale` has coordinate `1 / 2`. -/
theorem dyadicGrid_bot_val (bits scale : ℕ) :
    ((⊥ : DyadicGrid bits scale)).val = 1 / 2 := by
  have hEq : dyadicGridEquivFunBool bits scale (⊥ : DyadicGrid bits scale) =
      bitVecEquivFunBool bits (0 : BitVec bits) := by
    change (dyadicGridEquivFunBool bits scale)
        ((dyadicGridEquivFunBool bits scale).symm ⊥) = _
    rw [Equiv.apply_symm_apply]
    ext i
    simp [bitVecEquivFunBool_apply]
  rw [dyadicGrid_val_of_equiv_eq _ _ hEq]
  simp

/-- Top element of `DyadicGrid bits scale` has coordinate `1/2 + (2^bits - 1) / 2^scale`. -/
theorem dyadicGrid_top_val (bits scale : ℕ) :
    ((⊤ : DyadicGrid bits scale)).val =
      1 / 2 + ((2 ^ bits - 1 : ℕ) : ℝ) / (2 ^ scale : ℝ) := by
  have hEq : dyadicGridEquivFunBool bits scale (⊤ : DyadicGrid bits scale) =
      bitVecEquivFunBool bits (BitVec.allOnes bits) := by
    change (dyadicGridEquivFunBool bits scale)
        ((dyadicGridEquivFunBool bits scale).symm ⊤) = _
    rw [Equiv.apply_symm_apply]
    ext i
    simp [bitVecEquivFunBool_apply]
  rw [dyadicGrid_val_of_equiv_eq _ _ hEq, BitVec.toNat_allOnes]

/-! ### Specializations to the IEEE 754 52-bit interval and 53-bit dyadic algebras -/

/-- The repaired 52-bit IEEE 754 dyadic grid `{1/2 + k / 2^53 | k < 2^52} ⊂ [1/2, 1)`, matching
the exact 52-bit double-precision mantissa on `[1/2, 1)` under the paper's `dyadicSharp`. -/
abbrev DyadicHalfUnit : Type := DyadicGrid 52 53

/-- Every point of `DyadicHalfUnit` lies in `[1/2, 1)`. -/
theorem dyadicHalfUnit_mem_Ico (x : DyadicHalfUnit) : x.val ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have h := x.mem_Ico
  have htop : (1 / 2 : ℝ) + (2 ^ 52 : ℝ) / (2 ^ 53 : ℝ) = 1 := by norm_num
  rwa [htop] at h

/-- Meet on `DyadicHalfUnit` agrees with `rawMeet`. -/
theorem dyadicHalfUnit_inf_val (x y : DyadicHalfUnit) :
    (x ⊓ y).val = rawMeet x.val y.val :=
  dyadicGrid_inf_val x y

/-- Join on `DyadicHalfUnit` agrees with `rawJoin`. -/
theorem dyadicHalfUnit_sup_val (x y : DyadicHalfUnit) :
    (x ⊔ y).val = rawJoin x.val y.val :=
  dyadicGrid_sup_val x y

/-- Complement on `DyadicHalfUnit` agrees with the 52-bit complement `rawCompl52`
(`bitcmp(x^♯, 52)`). -/
theorem dyadicHalfUnit_compl_val (x : DyadicHalfUnit) :
    (xᶜ).val = rawCompl52 x.val :=
  dyadicGrid_compl_val x

/-- `DyadicHalfUnit` is a finite Boolean algebra of cardinality `2 ^ 52` isomorphic to
`Fin 52 → Bool`. -/
theorem card_dyadicHalfUnit : Fintype.card DyadicHalfUnit = 2 ^ 52 :=
  card_dyadicGrid 52 53

/-- Canonical equivalence `DyadicHalfUnit ≃ Fin (2 ^ 52)`. -/
noncomputable def dyadicHalfUnitEquivFin : DyadicHalfUnit ≃ Fin (2 ^ 52) :=
  dyadicGridEquivFin 52 53

/-- Canonical equivalence `DyadicHalfUnit ≃ BitVec 52`. -/
noncomputable def dyadicHalfUnitEquivBitVec : DyadicHalfUnit ≃ BitVec 52 :=
  dyadicGridEquivBitVec 52 53

/-- Canonical equivalence `DyadicHalfUnit ≃ (Fin 52 → Bool)`. -/
noncomputable def dyadicHalfUnitEquivFunBool : DyadicHalfUnit ≃ (Fin 52 → Bool) :=
  dyadicGridEquivFunBool 52 53

/-- Canonical Boolean order isomorphism `DyadicHalfUnit ≃o (Fin 52 → Bool)`. -/
noncomputable def dyadicHalfUnitOrderIsoFunBool : DyadicHalfUnit ≃o (Fin 52 → Bool) :=
  dyadicGridOrderIsoFunBool 52 53

/-- The 53-bit dyadic grid `{1/2 + k / 2^53 | k < 2^53} ⊂ [1/2, 3/2)` carrying the paper's exact
`dyadicSharp`, `rawMeet`, `rawJoin`, and 53-bit `rawCompl` (`bitcmp(x^♯, 53)`) operations. -/
abbrev DyadicGrid53 : Type := DyadicGrid 53 53

/-- Every point of `DyadicGrid53` lies in `[1/2, 3/2)`. -/
theorem dyadicGrid53_mem_Ico (x : DyadicGrid53) : x.val ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := by
  have h := x.mem_Ico
  have htop : (1 / 2 : ℝ) + (2 ^ 53 : ℝ) / (2 ^ 53 : ℝ) = 3 / 2 := by norm_num
  rwa [htop] at h

/-- Meet on `DyadicGrid53` agrees exactly with `rawMeet`. -/
theorem dyadicGrid53_inf_val (x y : DyadicGrid53) :
    (x ⊓ y).val = rawMeet x.val y.val :=
  dyadicGrid_inf_val x y

/-- Join on `DyadicGrid53` agrees exactly with `rawJoin`. -/
theorem dyadicGrid53_sup_val (x y : DyadicGrid53) :
    (x ⊔ y).val = rawJoin x.val y.val :=
  dyadicGrid_sup_val x y

/-- Complement on `DyadicGrid53` agrees exactly with the paper's 53-bit `rawCompl`
(`bitcmp(x^♯, 53)`). -/
theorem dyadicGrid53_compl_val (x : DyadicGrid53) :
    (xᶜ).val = rawCompl x.val :=
  dyadicGrid_compl_val x

/-- `DyadicGrid53` is a finite Boolean algebra of cardinality `2 ^ 53` isomorphic to
`Fin 53 → Bool`. -/
theorem card_dyadicGrid53 : Fintype.card DyadicGrid53 = 2 ^ 53 :=
  card_dyadicGrid 53 53

/-- Canonical Boolean order isomorphism `DyadicGrid53 ≃o (Fin 53 → Bool)`. -/
noncomputable def dyadicGrid53OrderIsoFunBool : DyadicGrid53 ≃o (Fin 53 → Bool) :=
  dyadicGridOrderIsoFunBool 53 53

/-- The 53-bit dyadic grid `{1/2 + k / 2^54 | k < 2^53} ⊂ [1/2, 1)` inside `[1/2, 1)` with
53 binary digits (step size `2 ^ (-54)`). -/
abbrev DyadicHalfUnit53 : Type := DyadicGrid 53 54

/-- Every point of `DyadicHalfUnit53` lies in `[1/2, 1)`. -/
theorem dyadicHalfUnit53_mem_Ico (x : DyadicHalfUnit53) : x.val ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have h := x.mem_Ico
  have htop : (1 / 2 : ℝ) + (2 ^ 53 : ℝ) / (2 ^ 54 : ℝ) = 1 := by norm_num
  rwa [htop] at h

/-- `DyadicHalfUnit53` is a finite Boolean algebra of cardinality `2 ^ 53` inside `[1/2, 1)`
isomorphic to `Fin 53 → Bool`. -/
theorem card_dyadicHalfUnit53 : Fintype.card DyadicHalfUnit53 = 2 ^ 53 :=
  card_dyadicGrid 53 54

/-! ### Binary expansion ambiguity identity -/

/-- Summability of the repeating binary tail $\sum_{n=0}^\infty (1/2)^{n+2}$. -/
theorem summable_binary_expansion_half :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2) := by
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hEq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [pow_add]
    ring
  rw [hEq]
  exact hgeom.mul_left (1 / 4 : ℝ)

/-- Binary expansion ambiguity identity $0.1000\cdots = 0.0111\cdots$:
$1/2 = \sum_{n=0}^{\infty} (1/2)^{n+2}$. -/
theorem binary_expansion_half_eq_tsum :
    (1 / 2 : ℝ) = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) := by
  have hEq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [pow_add]
    ring
  rw [hEq, tsum_mul_left, tsum_geometric_two]
  norm_num

end Papers.arxiv_2609_04982
