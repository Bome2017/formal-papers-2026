module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.InformationTheory.Coding.Binary.ParityExtension

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BCH / eBCH Component Codes, Bounded Distance Decoding, and Generalized Product Codes

This module formalizes Sections II-B, II-C, and II-D of Sisi Miao and Laurent Schmalen,
*Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes*
(`arXiv:2607.13719v1`):

1. **BCH and extended BCH (eBCH) component codes** (Section II-B, lines 60–66): primitive BCH
   parameter formulas ($n = 2^b - 1$, $d_{\mathrm{des}} = 2t + 1$, $d_{\mathrm{des}} + 1 = 2t + 2$,
   $R_{\mathrm{c}} = k / n$), connection to canonical binary cyclic codes
   `TauCeti.cyclicCodeOfGenPoly` via the narrow-sense BCH consecutive-root bound
   $d_{\mathrm{des}} \le d_{\mathrm{min}}$ and dimension lower bound $k \ge n - b t$, parity
   extension on `TauCeti.LinearCode (ZMod 2) ι` preserving dimension $k$ while mapping odd-weight
   words of weight $w$ to weight $w + 1$ and raising odd minimum distance from $d_{\mathrm{min}}$ to
   $d_{\mathrm{min}} + 1$, unchanged error-correcting radius $t$, erasure-correcting capability
   increase by $1$, and even pairwise distances in even binary codes.
2. **Bounded Distance Decoding (BDD)** (Section II-C, lines 67–81): the
   decoding operator `bdd`, failure preservation outside radius $t$, unique codeword recovery within
   radius $t$ whenever $2t + 1 \le d_{\mathrm{min}}$, and impossibility of BDD miscorrection
   (`isBddMiscorrection`) when the channel error weight is at most $t$.
3. **Generalized Product Codes (GPCs), Product Codes (PCs), and Staircase Codes (SCCs)**
   (Section II-D, lines 86–144): degree-2 block generalized product codes
   `GeneralizedProductCode` with check-to-variable and check-to-check Tanner-graph incidence maps,
   2D product codes `productCode C` with exact parameters $[N = n^2, K = k^2,
   d_{\mathrm{GPC}} = d_{\mathrm{min}}^2]$, concrete instantiation `pcGeneralizedProductCode C`
   matching `productCode C` along `finProdFinEquiv`, 1-indexed Tanner-graph mappings `pcPhiCV` and
   `pcPhiCC` (verified on Figure 1), and staircase-code rate `sccRate` and zipper-buffer mappings
   `sccPhiCC` and `sccPhiCV` with transpose involution identities (verified on Figure 2).

## Main declarations

- `Papers.arxiv_2607_13719.primitiveBchLength`, `Papers.arxiv_2607_13719.bchDesignedDist`,
  `Papers.arxiv_2607_13719.ebchDesignedDist`, `Papers.arxiv_2607_13719.codeRate`,
  `Papers.arxiv_2607_13719.bchDesignedDist_le_hammingMinDist_cyclicCodeOfGenPoly`,
  `Papers.arxiv_2607_13719.sub_le_finrank_cyclicCodeOfGenPoly`,
  `Papers.arxiv_2607_13719.finrank_parityExtension`,
  `Papers.arxiv_2607_13719.hammingMinDist_parityExtension_of_odd`.
- `Papers.arxiv_2607_13719.bdd`, `Papers.arxiv_2607_13719.bdd_eq_of_mem_of_hammingDist_le`,
  `Papers.arxiv_2607_13719.isBddMiscorrection`,
  `Papers.arxiv_2607_13719.not_isBddMiscorrection_of_hammingDist_le`.
- `Papers.arxiv_2607_13719.GeneralizedProductCode`,
  `Papers.arxiv_2607_13719.GeneralizedProductCode.code`,
  `Papers.arxiv_2607_13719.productCode`, `Papers.arxiv_2607_13719.finrank_productCode`,
  `Papers.arxiv_2607_13719.hammingMinDist_productCode`,
  `Papers.arxiv_2607_13719.productCode_parameters`,
  `Papers.arxiv_2607_13719.pcGeneralizedProductCode`,
  `Papers.arxiv_2607_13719.mem_pcGeneralizedProductCode_iff`.
- `Papers.arxiv_2607_13719.pcPhiCV`, `Papers.arxiv_2607_13719.pcPhiCC`,
  `Papers.arxiv_2607_13719.sccRate`, `Papers.arxiv_2607_13719.sccPhiCC`,
  `Papers.arxiv_2607_13719.sccPhiCV`, `Papers.arxiv_2607_13719.sccPhiCC_transpose`,
  `Papers.arxiv_2607_13719.sccPhiCV_transpose`.

## Source correspondence

- `content.tex`:
  - Section II-B (BCH and eBCH codes, lines 60–66)
  - Section II-C (`\label{sec:BDDforBCH}`, Bounded Distance Decoding, lines 67–81)
  - Section II-D (Generalized Product Codes, lines 86–104)
  - Section II-D1 (`\label{sec:pc}`, Product Codes, lines 105–118,
    `figures/PCillustration.tex`)
  - Section II-D2 (`\label{sec:scc}`, Staircase Codes,
    lines 126–144, `figures/SCCillustation.tex`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset Polynomial Set TauCeti

/-!
### Section II-B & II-C: BCH / eBCH Component Codes, Parity Extension, and BDD

Source: `content.tex` lines 60–81.
-/

section BCHAndBDD

/-- Block length $n = 2^b - 1$ of a primitive binary BCH code over $\mathbb{F}_{2^b}$. -/
def primitiveBchLength (b : ℕ) : ℕ :=
  2 ^ b - 1

/-- Defining equation for `primitiveBchLength`. -/
theorem primitiveBchLength_def (b : ℕ) : primitiveBchLength b = 2 ^ b - 1 := rfl

/-- Designed minimum distance $d_{\mathrm{des}} = 2t + 1$ of a primitive narrow-sense binary BCH
code with error-correcting capability $t$. -/
def bchDesignedDist (t : ℕ) : ℕ :=
  2 * t + 1

/-- Defining equation for `bchDesignedDist`. -/
theorem bchDesignedDist_def (t : ℕ) : bchDesignedDist t = 2 * t + 1 := rfl

/-- Designed minimum distance $d_{\mathrm{des}} + 1 = 2t + 2$ of an extended binary BCH (eBCH)
code with error-correcting capability $t$. -/
def ebchDesignedDist (t : ℕ) : ℕ :=
  2 * t + 2

/-- Defining equation for `ebchDesignedDist`. -/
theorem ebchDesignedDist_def (t : ℕ) : ebchDesignedDist t = 2 * t + 2 := rfl

@[simp, grind =]
theorem ebchDesignedDist_eq_bchDesignedDist_add_one (t : ℕ) :
    ebchDesignedDist t = bchDesignedDist t + 1 := rfl

/-- Guaranteed error-correcting capability $\lfloor (d_{\mathrm{des}} - 1) / 2 \rfloor = t$ of a
binary BCH code with designed distance $2t + 1$. -/
@[simp, grind =]
theorem bchDesignedDist_sub_one_div_two (t : ℕ) :
    (bchDesignedDist t - 1) / 2 = t := by
  rw [bchDesignedDist_def]
  omega

/-- Guaranteed error-correcting capability $\lfloor (d_{\mathrm{eBCH}} - 1) / 2 \rfloor = t$ of an
extended binary BCH code with designed distance $2t + 2$, matching that of the unextended code. -/
theorem ebchDesignedDist_sub_one_div_two (t : ℕ) :
    (ebchDesignedDist t - 1) / 2 = t := by
  rw [ebchDesignedDist_def]
  omega

/-- Guaranteed erasure-correcting capability $d_{\mathrm{eBCH}} - 1 = (d_{\mathrm{des}} - 1) + 1$
of an extended binary BCH code, exceeding that of the unextended code by $1$. -/
theorem ebchDesignedDist_sub_one_eq (t : ℕ) :
    ebchDesignedDist t - 1 = (bchDesignedDist t - 1) + 1 := by
  rw [ebchDesignedDist_def, bchDesignedDist_def]
  omega

/-- Component code rate $R_{\mathrm{c}} = k / n$. -/
noncomputable def codeRate (k n : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ)

/-- Defining equation for `codeRate`. -/
theorem codeRate_def (k n : ℕ) : codeRate k n = (k : ℝ) / (n : ℝ) := rfl

/-- Narrow-sense binary BCH minimum-distance bound: if a nonzero binary cyclic code
`cyclicCodeOfGenPoly n g` has generator polynomial `g` vanishing at the $2t$ consecutive powers
$\beta^1, \beta^2, \ldots, \beta^{2t}$ of a primitive $n$-th root of unity $\beta$ in an extension
field $K$, then its minimum Hamming distance is at least `bchDesignedDist t = 2 * t + 1`. -/
theorem bchDesignedDist_le_hammingMinDist_cyclicCodeOfGenPoly {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n t : ℕ} [NeZero n] {g : Polynomial (ZMod 2)}
    (hne_bot : cyclicCodeOfGenPoly n g ≠ ⊥) {β : K} (hβ : IsPrimitiveRoot β n)
    (hroots : ∀ j < 2 * t, Polynomial.aeval (β ^ (1 + (j : ℤ))) g = 0) :
    bchDesignedDist t ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → ZMod 2)).hammingMinDist := by
  apply bch_le_hammingMinDist_cyclicCodeOfGenPoly hne_bot hβ 1
  · rw [bchDesignedDist_def]
    omega
  · intro j hj
    rw [bchDesignedDist_def] at hj
    exact hroots j (by omega)

/-- Binary BCH dimension lower bound: for a generator polynomial $g \mid X^n - 1$ over
$\mathbb{F}_2$ of degree at most $b t$ (arising as the product of at most $t$ minimal polynomials
of degree at most $b$ over $\mathbb{F}_{2^b}$), the cyclic code `cyclicCodeOfGenPoly n g` has
dimension $k \ge n - b t$. -/
theorem sub_le_finrank_cyclicCodeOfGenPoly {n b t : ℕ} [NeZero n] {g : Polynomial (ZMod 2)}
    (hg : g ∣ Polynomial.X ^ n - 1) (hdeg : g.natDegree ≤ b * t) :
    n - b * t ≤ Module.finrank (ZMod 2) (cyclicCodeOfGenPoly n g) := by
  rw [finrank_cyclicCodeOfGenPoly hg]
  omega

variable {ι : Type*} [Fintype ι]

/-- Parity extension preserves the dimension $k$ of any binary linear code. -/
theorem finrank_parityExtension (C : LinearCode (ZMod 2) ι) :
    Module.finrank (ZMod 2) (parityExtension C) = Module.finrank (ZMod 2) C :=
  (parityExtensionEquiv C).symm.finrank_eq

/-- Decomposition of the Hamming weight of a parity-extended binary word into the original weight
plus the parity-bit weight. -/
theorem hammingNorm_parityExtend_eq (x : ι → ZMod 2) :
    hammingNorm (parityExtend x) =
      (if ∑ i, x i = 0 then 0 else 1) + hammingNorm x := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_option]
  simp only [parityExtend_none, neg_ne_zero, parityExtend_some, ite_not]

private theorem sum_eq_natCast_hammingNorm (x : ι → ZMod 2) :
    ∑ i, x i = (hammingNorm x : ZMod 2) := by
  have h := dotProduct_one_eq_hammingNorm x
  simpa only [dotProduct, Pi.one_apply, mul_one] using h

/-- Parity extension maps any even-weight binary word of weight $w$ to an extended word of the
same weight $w$. -/
theorem hammingNorm_parityExtend_of_even {x : ι → ZMod 2} (hx : Even (hammingNorm x)) :
    hammingNorm (parityExtend x) = hammingNorm x := by
  have hzero : ∑ i, x i = 0 := by
    rw [sum_eq_natCast_hammingNorm, ZMod.natCast_eq_zero_iff_even]
    exact hx
  rw [hammingNorm_parityExtend_eq]
  simp [hzero]

/-- Parity extension maps any odd-weight binary word of weight $w$ to an extended word of even
weight $w + 1$. -/
theorem hammingNorm_parityExtend_of_odd {x : ι → ZMod 2} (hx : Odd (hammingNorm x)) :
    hammingNorm (parityExtend x) = hammingNorm x + 1 := by
  have hne : ∑ i, x i ≠ 0 := by
    rw [sum_eq_natCast_hammingNorm, ne_eq, ZMod.natCast_eq_zero_iff_even, ← Nat.not_odd_iff_even]
    exact not_not.mpr hx
  rw [hammingNorm_parityExtend_eq]
  simp [hne, add_comm]

/-- Every parity-extended binary word has even Hamming weight. -/
theorem even_hammingNorm_parityExtend (x : ι → ZMod 2) :
    Even (hammingNorm (parityExtend x)) := by
  rcases Nat.even_or_odd (hammingNorm x) with he | ho
  · rw [hammingNorm_parityExtend_of_even he]
    exact he
  · rw [hammingNorm_parityExtend_of_odd ho]
    exact Odd.add_odd ho odd_one

/-- In an even binary linear code, the Hamming distance between any two codewords is even. -/
theorem even_hammingDist_of_isEven {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsEven C)
    {c₁ c₂ : ι → ZMod 2} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    Even (hammingDist c₁ c₂) := by
  rw [hammingDist_eq_hammingNorm]
  exact BinaryCode.isEven_iff.mp hC (-c₁ + c₂) (C.add_mem (C.neg_mem hc₁) hc₂)

private theorem toAddSubgroup_ne_bot {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {C : Submodule (ZMod 2) M} (hC : C ≠ ⊥) :
    C.toAddSubgroup ≠ ⊥ := by
  intro hbot
  apply hC
  ext x
  exact AddSubgroup.ext_iff.mp hbot x

/-- Extending a nonzero binary linear code $C$ whose minimum Hamming distance $d_{\mathrm{min}}$ is
odd produces an extended code `parityExtension C` of minimum Hamming distance
$d_{\mathrm{min}} + 1$. -/
theorem hammingMinDist_parityExtension_of_odd {C : LinearCode (ZMod 2) ι}
    (hC : C ≠ ⊥) (hodd : Odd (hammingMinDist (C : Set (ι → ZMod 2)))) :
    hammingMinDist (parityExtension C : Set (Option ι → ZMod 2)) =
      hammingMinDist (C : Set (ι → ZMod 2)) + 1 := by
  have hP : parityExtension C ≠ ⊥ := by
    intro hbot
    apply hC
    have hle : parityExtension C ≤ parityExtension (⊥ : LinearCode (ZMod 2) ι) := by
      simp [hbot]
    exact le_antisymm (parityExtension_le_parityExtension_iff.mp hle) bot_le
  apply le_antisymm
  · obtain ⟨x, hx, hx0, hxw⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) (toAddSubgroup_ne_bot hC)
    rw [Submodule.coe_toAddSubgroup] at hxw
    have hpx : parityExtend x ∈ parityExtension C := by
      rw [parityExtension_def]
      exact Submodule.mem_map_of_mem hx
    have hpx0 : parityExtend x ≠ 0 := fun h ↦ hx0 (parityExtend_injective (by simpa using h))
    have hle := Set.hammingMinDist_le_hammingNorm (parityExtension C).zero_mem hpx hpx0
    have hodd_x : Odd (hammingNorm x) := by
      simpa [hxw] using hodd
    rw [hammingNorm_parityExtend_of_odd hodd_x] at hle
    simpa [hxw] using hle
  · rw [← Submodule.coe_toAddSubgroup (parityExtension C),
      Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hP)]
    intro y hy hy0
    have hy' : y ∈ parityExtension C := hy
    rw [parityExtension_def] at hy'
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy'
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by simp [h])
    have hle : hammingMinDist (C : Set (ι → ZMod 2)) ≤ hammingNorm x :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
    rcases Nat.even_or_odd (hammingNorm x) with he | ho
    · rw [hammingNorm_parityExtend_of_even he]
      have hne : hammingMinDist (C : Set (ι → ZMod 2)) ≠ hammingNorm x := by
        intro heq
        rw [← heq] at he
        exact (Nat.not_even_iff_odd.mpr hodd) he
      omega
    · rw [hammingNorm_parityExtend_of_odd ho]
      omega

/-- Extending a nonzero binary $[n, k, d_{\mathrm{min}}]$ linear code with odd minimum distance
yields an extended $[n + 1, k, d_{\mathrm{min}} + 1]$ code. -/
theorem parityExtension_parameters {C : LinearCode (ZMod 2) ι}
    (hC : C ≠ ⊥) (hodd : Odd (hammingMinDist (C : Set (ι → ZMod 2)))) :
    Fintype.card (Option ι) = Fintype.card ι + 1 ∧
      Module.finrank (ZMod 2) (parityExtension C) = Module.finrank (ZMod 2) C ∧
      hammingMinDist (parityExtension C : Set (Option ι → ZMod 2)) =
        hammingMinDist (C : Set (ι → ZMod 2)) + 1 :=
  ⟨Fintype.card_option, finrank_parityExtension C, hammingMinDist_parityExtension_of_odd hC hodd⟩

/-- Bounded Distance Decoding (BDD) rule: $\mathrm{BDD}(\bm{y}) = \bm{c}$ if there exists a
codeword $\bm{c} \in C$ with $\mathrm{d}(\bm{y}, \bm{c}) \le t$, and $\bm{y}$ otherwise. -/
noncomputable def bdd (C : Set (ι → ZMod 2)) (t : ℕ) (y : ι → ZMod 2) : ι → ZMod 2 := by
  classical
  exact if h : ∃ c ∈ C, hammingDist y c ≤ t then h.choose else y

/-- Defining equation for `bdd`. -/
theorem bdd_def (C : Set (ι → ZMod 2)) (t : ℕ) (y : ι → ZMod 2) :
    bdd C t y = by
      classical
      exact if h : ∃ c ∈ C, hammingDist y c ≤ t then h.choose else y := rfl

/-- If no codeword lies within Hamming distance $t$ of $\bm{y}$, `bdd` declares failure and returns
$\bm{y}$ unchanged. -/
theorem bdd_eq_self_of_forall_gt {C : Set (ι → ZMod 2)} {t : ℕ} {y : ι → ZMod 2}
    (h : ∀ c ∈ C, t < hammingDist y c) :
    bdd C t y = y := by
  classical
  have hnot : ¬ ∃ c ∈ C, hammingDist y c ≤ t := by
    rintro ⟨c, hc, hle⟩
    exact (h c hc).not_ge hle
  rw [bdd_def]
  simp [hnot]

/-- If some codeword lies within Hamming distance $t$ of $\bm{y}$, `bdd` outputs a codeword in $C$
at Hamming distance at most $t$ from $\bm{y}$. -/
theorem bdd_mem_and_hammingDist_le {C : Set (ι → ZMod 2)} {t : ℕ} {y : ι → ZMod 2}
    (h : ∃ c ∈ C, hammingDist y c ≤ t) :
    bdd C t y ∈ C ∧ hammingDist y (bdd C t y) ≤ t := by
  classical
  rw [bdd_def]
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$ and $\bm{c} \in C$ satisfies
$\mathrm{d}(\bm{y}, \bm{c}) \le t$, `bdd C t y` uniquely recovers $\bm{c}$. -/
theorem bdd_eq_of_mem_of_hammingDist_le {C : Set (ι → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) {c y : ι → ZMod 2}
    (hc : c ∈ C) (hdist : hammingDist y c ≤ t) :
    bdd C t y = c := by
  have hex : ∃ c' ∈ C, hammingDist y c' ≤ t := ⟨c, hc, hdist⟩
  obtain ⟨hc', hdist'⟩ := bdd_mem_and_hammingDist_le hex
  have hb₁ : y ∈ hammingBall (bdd C t y) t := by
    rw [mem_hammingBall, hammingDist_comm]
    exact hdist'
  have hb₂ : y ∈ hammingBall c t := by
    rw [mem_hammingBall, hammingDist_comm]
    exact hdist
  exact eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc' hc hb₁ hb₂

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, every valid codeword $\bm{c} \in C$ is fixed by
`bdd C t`. -/
theorem bdd_eq_self_of_mem {C : Set (ι → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) {c : ι → ZMod 2} (hc : c ∈ C) :
    bdd C t c = c :=
  bdd_eq_of_mem_of_hammingDist_le hd hc (by simp)

/-- A BDD miscorrection occurs relative to transmitted codeword $\bm{x}$ when there exists a
distinct codeword $\bm{c} \in C \setminus \{\bm{x}\}$ within Hamming distance $t$ of the received
word $\bm{y}$. -/
def isBddMiscorrection (C : Set (ι → ZMod 2)) (t : ℕ) (x y : ι → ZMod 2) : Prop :=
  ∃ c ∈ C, c ≠ x ∧ hammingDist y c ≤ t

/-- Defining equation for `isBddMiscorrection`. -/
theorem isBddMiscorrection_def (C : Set (ι → ZMod 2)) (t : ℕ) (x y : ι → ZMod 2) :
    isBddMiscorrection C t x y = (∃ c ∈ C, c ≠ x ∧ hammingDist y c ≤ t) := rfl

@[simp, grind =]
theorem isBddMiscorrection_iff {C : Set (ι → ZMod 2)} {t : ℕ} {x y : ι → ZMod 2} :
    isBddMiscorrection C t x y ↔ ∃ c ∈ C, c ≠ x ∧ hammingDist y c ≤ t := Iff.rfl

/-- Zero BDD miscorrection within radius $t$: when $2t + 1 \le d_{\mathrm{min}}(C)$ and the number
of channel errors satisfies $\mathrm{d}(\bm{y}, \bm{x}) \le t$ for a transmitted codeword
$\bm{x} \in C$, no BDD miscorrection can occur. -/
theorem not_isBddMiscorrection_of_hammingDist_le {C : Set (ι → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) {x y : ι → ZMod 2}
    (hx : x ∈ C) (hyx : hammingDist y x ≤ t) :
    ¬ isBddMiscorrection C t x y := by
  rintro ⟨c, hc, hne, hyc⟩
  have hb₁ : y ∈ hammingBall c t := by
    rw [mem_hammingBall, hammingDist_comm]
    exact hyc
  have hb₂ : y ∈ hammingBall x t := by
    rw [mem_hammingBall, hammingDist_comm]
    exact hyx
  exact hne (eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc hx hb₁ hb₂)

end BCHAndBDD

/-!
### Section II-D: Generalized Product Codes, Product Codes (PCs), and Staircase Codes (SCCs)

Source: `content.tex` lines 86–144, `figures/PCillustration.tex`, and
`figures/SCCillustation.tex`.
-/

section GeneralizedProductCodeCarrier

/-- A block **Generalized Product Code (GPC)** whose generalized Tanner graph has $N$ degree-two
variable nodes, $M$ check nodes all employing the same binary linear component code of length $n$,
check-to-variable incidence map $\phi_{\mathrm{cv}} : \mathrm{Fin}\,M \to \mathrm{Fin}\,n \to
\mathrm{Fin}\,N$, partner check-to-check map $\phi_{\mathrm{cc}} : \mathrm{Fin}\,M \to
\mathrm{Fin}\,n \to \mathrm{Fin}\,M$, and partner local slot map. -/
@[ext]
structure GeneralizedProductCode (N M n : ℕ) where
  /-- Common binary linear component code enforced at each of the $M$ check nodes. -/
  componentCode : LinearCode (ZMod 2) (Fin n)
  /-- Check-to-variable incidence map sending the $\kappa$-th slot of check node $j$ to its
  variable node in `Fin N`. -/
  phiCV : Fin M → Fin n → Fin N
  /-- Check-to-check map sending the $\kappa$-th slot of check node $j$ to the distinct partner
  check node sharing the variable node `phiCV j κ`. -/
  phiCC : Fin M → Fin n → Fin M
  /-- Local coordinate slot in the partner check node `phiCC j κ` corresponding to `phiCV j κ`. -/
  partnerSlot : Fin M → Fin n → Fin n
  /-- Distinct slots of a single check node connect to distinct variable nodes. -/
  phiCV_injective : ∀ j : Fin M, Function.Injective (phiCV j)
  /-- The partner check node sharing a variable node with check node $j$ is distinct from $j$. -/
  phiCC_ne : ∀ (j : Fin M) (κ : Fin n), phiCC j κ ≠ j
  /-- Partner check-node compatibility: `phiCC j κ` meets the same variable node at slot
  `partnerSlot j κ`. -/
  phiCV_phiCC : ∀ (j : Fin M) (κ : Fin n), phiCV (phiCC j κ) (partnerSlot j κ) = phiCV j κ
  /-- Involution law for the check-to-check map across a degree-two variable node. -/
  phiCC_involutive : ∀ (j : Fin M) (κ : Fin n), phiCC (phiCC j κ) (partnerSlot j κ) = j
  /-- Involution law for the partner slot map across a degree-two variable node. -/
  partnerSlot_involutive :
    ∀ (j : Fin M) (κ : Fin n), partnerSlot (phiCC j κ) (partnerSlot j κ) = κ
  /-- Every variable node participates in at least one check node (and hence in its distinct
  partner check node as well). -/
  surjective_phiCV : ∀ v : Fin N, ∃ j κ, phiCV j κ = v
  /-- Exact degree-two variable-node uniqueness: any two check-node incidences hitting the same
  variable node are either identical or partners under `phiCC` and `partnerSlot`. -/
  phiCV_eq_iff : ∀ (j₁ : Fin M) (κ₁ : Fin n) (j₂ : Fin M) (κ₂ : Fin n),
    phiCV j₁ κ₁ = phiCV j₂ κ₂ →
      (j₁ = j₂ ∧ κ₁ = κ₂) ∨ (j₂ = phiCC j₁ κ₁ ∧ κ₂ = partnerSlot j₁ κ₁)

namespace GeneralizedProductCode

variable {N M n : ℕ}

/-- The block binary linear code of length $N$ defined by a `GeneralizedProductCode`, consisting of
all words `y : Fin N → ZMod 2` whose restriction to every check node belongs to
`G.componentCode`. -/
def code (G : GeneralizedProductCode N M n) : LinearCode (ZMod 2) (Fin N) where
  carrier := {y | ∀ j : Fin M, (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode}
  add_mem' hy₁ hy₂ j := G.componentCode.add_mem (hy₁ j) (hy₂ j)
  zero_mem' _ := G.componentCode.zero_mem
  smul_mem' a _ hy j := G.componentCode.smul_mem a (hy j)

/-- Defining equation for `GeneralizedProductCode.code`. -/
theorem code_def (G : GeneralizedProductCode N M n) :
    (G.code : Set (Fin N → ZMod 2)) =
      {y | ∀ j : Fin M, (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode} := rfl

@[simp, grind =]
theorem mem_code_iff {G : GeneralizedProductCode N M n} {y : Fin N → ZMod 2} :
    y ∈ G.code ↔ ∀ j : Fin M, (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode := Iff.rfl

/-- The fixed-point-free Tanner-edge involution exchanging each check-node incidence `(j, κ)` with
its partner incidence `(G.phiCC j κ, G.partnerSlot j κ)` across the shared variable node. -/
def partnerEquiv (G : GeneralizedProductCode N M n) : Equiv.Perm (Fin M × Fin n) where
  toFun p := (G.phiCC p.1 p.2, G.partnerSlot p.1 p.2)
  invFun p := (G.phiCC p.1 p.2, G.partnerSlot p.1 p.2)
  left_inv p := Prod.ext (G.phiCC_involutive p.1 p.2) (G.partnerSlot_involutive p.1 p.2)
  right_inv p := Prod.ext (G.phiCC_involutive p.1 p.2) (G.partnerSlot_involutive p.1 p.2)

@[simp, grind =]
theorem partnerEquiv_apply (G : GeneralizedProductCode N M n) (p : Fin M × Fin n) :
    G.partnerEquiv p = (G.phiCC p.1 p.2, G.partnerSlot p.1 p.2) := rfl

/-- The Tanner-edge involution `partnerEquiv` has no fixed points because `G.phiCC j κ ≠ j`. -/
theorem partnerEquiv_ne_self (G : GeneralizedProductCode N M n) (p : Fin M × Fin n) :
    G.partnerEquiv p ≠ p := by
  intro h
  exact G.phiCC_ne p.1 p.2 (congrArg Prod.fst h)

/-- Every variable node in a `GeneralizedProductCode` is incident to two distinct check nodes. -/
theorem exists_two_distinct_checkNodes (G : GeneralizedProductCode N M n) (v : Fin N) :
    ∃ (j₁ j₂ : Fin M) (κ₁ κ₂ : Fin n),
      j₁ ≠ j₂ ∧ G.phiCV j₁ κ₁ = v ∧ G.phiCV j₂ κ₂ = v := by
  obtain ⟨j, κ, hjv⟩ := G.surjective_phiCV v
  refine ⟨j, G.phiCC j κ, κ, G.partnerSlot j κ, (G.phiCC_ne j κ).symm, hjv, ?_⟩
  rw [G.phiCV_phiCC, hjv]

/-- Exact degree-two Tanner-edge incidence: every variable node `v : Fin N` is hit by exactly two
check-node slot pairs `(j, κ) : Fin M × Fin n`. -/
theorem card_incidentEdges_eq_two (G : GeneralizedProductCode N M n) (v : Fin N) :
    ((Finset.univ : Finset (Fin M × Fin n)).filter fun p ↦ G.phiCV p.1 p.2 = v).card = 2 := by
  obtain ⟨j, κ, hjv⟩ := G.surjective_phiCV v
  have hset : ((Finset.univ : Finset (Fin M × Fin n)).filter fun p ↦ G.phiCV p.1 p.2 = v) =
      {(j, κ), G.partnerEquiv (j, κ)} := by
    ext ⟨j', κ'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, partnerEquiv_apply, Prod.mk.injEq]
    constructor
    · intro hv
      rcases G.phiCV_eq_iff j κ j' κ' (hjv.trans hv.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hjv
      · rw [G.phiCV_phiCC, hjv]
  rw [hset]
  exact Finset.card_pair (G.partnerEquiv_ne_self (j, κ)).symm

/-- Exact degree-two check-node neighborhood: every variable node `v : Fin N` belongs to exactly
two check nodes in `Fin M`. -/
theorem card_incidentCheckNodes_eq_two (G : GeneralizedProductCode N M n) (v : Fin N) :
    ((Finset.univ : Finset (Fin M)).filter
      fun j ↦ @decide (∃ κ, G.phiCV j κ = v) (Classical.dec _)).card = 2 := by
  obtain ⟨j, κ, hjv⟩ := G.surjective_phiCV v
  have hset : ((Finset.univ : Finset (Fin M)).filter
      fun j' ↦ @decide (∃ κ', G.phiCV j' κ' = v) (Classical.dec _)) = {j, G.phiCC j κ} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq _ (Classical.dec _),
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨κ', hv⟩
      rcases G.phiCV_eq_iff j κ j' κ' (hjv.trans hv.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨κ, hjv⟩
      · exact ⟨G.partnerSlot j κ, by rw [G.phiCV_phiCC, hjv]⟩
  rw [hset]
  exact Finset.card_pair (G.phiCC_ne j κ).symm

/-- Double-counting identity for degree-two Generalized Product Codes: $2 N = M n$. -/
theorem two_mul_eq_mul (G : GeneralizedProductCode N M n) : 2 * N = M * n := by
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin M × Fin n)))
    (t := (Finset.univ : Finset (Fin N)))
    (g := fun p ↦ G.phiCV p.1 p.2)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, G.card_incidentEdges_eq_two, Finset.sum_const, smul_eq_mul] at hfib
  linarith

end GeneralizedProductCode

end GeneralizedProductCodeCarrier

section ProductAndStaircaseCodes

variable {n : ℕ}

/-- The 2D **Product Code (PC)** associated with a binary linear component code
`C : LinearCode (ZMod 2) (Fin n)` consists of all $n \times n$ binary arrays whose rows and
columns are codewords of `C`. -/
def productCode (C : LinearCode (ZMod 2) (Fin n)) :
    LinearCode (ZMod 2) (Fin n × Fin n) where
  carrier := {x | (∀ i : Fin n, (fun j ↦ x (i, j)) ∈ C) ∧
    (∀ j : Fin n, (fun i ↦ x (i, j)) ∈ C)}
  add_mem' hx hy :=
    ⟨fun i ↦ C.add_mem (hx.1 i) (hy.1 i), fun j ↦ C.add_mem (hx.2 j) (hy.2 j)⟩
  zero_mem' := ⟨fun _ ↦ C.zero_mem, fun _ ↦ C.zero_mem⟩
  smul_mem' a _ hx :=
    ⟨fun i ↦ C.smul_mem a (hx.1 i), fun j ↦ C.smul_mem a (hx.2 j)⟩

/-- Defining equation for `productCode`. -/
theorem productCode_def (C : LinearCode (ZMod 2) (Fin n)) :
    (productCode C : Set (Fin n × Fin n → ZMod 2)) =
      {x | (∀ i : Fin n, (fun j ↦ x (i, j)) ∈ C) ∧
        (∀ j : Fin n, (fun i ↦ x (i, j)) ∈ C)} := rfl

@[simp, grind =]
theorem mem_productCode_iff {C : LinearCode (ZMod 2) (Fin n)} {x : Fin n × Fin n → ZMod 2} :
    x ∈ productCode C ↔
      (∀ i : Fin n, (fun j ↦ x (i, j)) ∈ C) ∧ (∀ j : Fin n, (fun i ↦ x (i, j)) ∈ C) :=
  Iff.rfl

/-- Decomposition of the Hamming weight of a 2D array into the sum of its row weights. -/
theorem hammingNorm_prod_eq_sum_rows (x : Fin n × Fin n → ZMod 2) :
    hammingNorm x = ∑ i : Fin n, hammingNorm (fun j ↦ x (i, j)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← Fintype.sum_prod_type']

/-- Decomposition of the Hamming weight of a 2D array into the sum of its column weights. -/
theorem hammingNorm_prod_eq_sum_cols (x : Fin n × Fin n → ZMod 2) :
    hammingNorm x = ∑ j : Fin n, hammingNorm (fun i ↦ x (i, j)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type_right]

/-- Outer-product array $(i, j) \mapsto c_i \cdot c'_j$ of two component words $c, c' \in C$. -/
def outerProductWord (c c' : Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun p ↦ c p.1 * c' p.2

/-- Defining equation for `outerProductWord`. -/
theorem outerProductWord_def (c c' : Fin n → ZMod 2) :
    outerProductWord c c' = fun p ↦ c p.1 * c' p.2 := rfl

@[simp, grind =]
theorem outerProductWord_apply (c c' : Fin n → ZMod 2) (p : Fin n × Fin n) :
    outerProductWord c c' p = c p.1 * c' p.2 := rfl

/-- If $c, c' \in C$, then their outer-product array belongs to `productCode C`. -/
theorem outerProductWord_mem_productCode {C : LinearCode (ZMod 2) (Fin n)}
    {c c' : Fin n → ZMod 2} (hc : c ∈ C) (hc' : c' ∈ C) :
    outerProductWord c c' ∈ productCode C := by
  rw [mem_productCode_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · change (c i • c') ∈ C
    exact C.smul_mem (c i) hc'
  · change (fun i ↦ c i * c' j) ∈ C
    have hcol : (fun i ↦ c i * c' j) = c' j • c := by
      ext i; simp [mul_comm]
    rw [hcol]
    exact C.smul_mem (c' j) hc

/-- Over $\mathbb{F}_2$, the Hamming weight of the outer product of two words equals the product of
their Hamming weights. -/
theorem hammingNorm_outerProductWord (c c' : Fin n → ZMod 2) :
    hammingNorm (outerProductWord c c') = hammingNorm c * hammingNorm c' := by
  rw [outerProductWord_def, hammingNorm_prod_eq_sum_rows]
  have hrow (i : Fin n) :
      hammingNorm (fun j ↦ c i * c' j) = (if c i ≠ 0 then 1 else 0) * hammingNorm c' := by
    rcases eq_or_ne (c i) 0 with h0 | h1
    · have hzero : (fun j ↦ c i * c' j) = 0 := by
        ext j; simp [h0]
      rw [hzero, hammingNorm_zero]
      simp [h0]
    · have hci : c i = 1 := by
        generalize hc : c i = a at h1 ⊢
        clear hc
        revert a h1
        decide
      have hone : (fun j ↦ c i * c' j) = c' := by
        ext j; simp [hci]
      rw [hone]
      simp [hci]
  have hsum : (∑ i : Fin n, (if c i ≠ 0 then 1 else 0)) = hammingNorm c := by
    simp [hammingNorm, Finset.card_filter]
  simp_rw [hrow]
  rw [← Finset.sum_mul, hsum]

/-- **Product-code dimension theorem**: for any binary linear component code
$C \le \mathbb{F}_2^n$ of dimension $k$, the 2D product code `productCode C` has dimension
$K = k^2$. -/
theorem finrank_productCode (C : LinearCode (ZMod 2) (Fin n)) :
    Module.finrank (ZMod 2) (productCode C) = (Module.finrank (ZMod 2) C) ^ 2 := by
  classical
  let ι := Module.Free.ChooseBasisIndex (ZMod 2) C
  let b : Module.Basis ι (ZMod 2) C := Module.Free.chooseBasis (ZMod 2) C
  obtain ⟨Q, hCQ⟩ := Submodule.exists_isCompl C
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] C := C.projectionOnto Q hCQ
  have hπ (c : C) : π (c : Fin n → ZMod 2) = c := Submodule.projectionOnto_apply_left hCQ c
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) := b.equivFun.toLinearMap.comp π
  have hsub (f : ι → ZMod 2) :
      (fun j ↦ ∑ v : ι, f v * (b v : Fin n → ZMod 2) j) =
        ((∑ v : ι, f v • b v : C) : Fin n → ZMod 2) := by
    ext j
    simp
  have hφ_mem {w : Fin n → ZMod 2} (hw : w ∈ C) (j : Fin n) :
      ∑ v : ι, φ w v * (b v : Fin n → ZMod 2) j = w j := by
    have hφw : φ w = b.equivFun ⟨w, hw⟩ := by
      change b.equivFun (π (⟨w, hw⟩ : C)) = b.equivFun ⟨w, hw⟩
      rw [hπ]
    rw [hφw, congrFun (hsub (b.equivFun ⟨w, hw⟩)) j, b.sum_equivFun]
  have hφ_basis (f : ι → ZMod 2) :
      φ (fun j ↦ ∑ v : ι, f v * (b v : Fin n → ZMod 2) j) = f := by
    ext u
    rw [hsub]
    simp [φ, hπ, Finsupp.single_apply]
  let toProduct : (ι × ι → ZMod 2) →ₗ[ZMod 2] productCode C :=
    { toFun := fun α ↦
        ⟨∑ p : ι × ι, α p • outerProductWord (b p.1 : Fin n → ZMod 2) (b p.2 : Fin n → ZMod 2),
          (productCode C).sum_mem fun p _ ↦
            (productCode C).smul_mem (α p) (outerProductWord_mem_productCode (b p.1).2 (b p.2).2)⟩
      map_add' := fun α β ↦ by
        ext p
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by
        ext p
        simp [mul_smul, Finset.smul_sum] }
  have htoProduct_apply (α : ι × ι → ZMod 2) (i j : Fin n) :
      (toProduct α : Fin n × Fin n → ZMod 2) (i, j) =
        ∑ v : ι, (∑ u : ι, α (u, v) * (b u : Fin n → ZMod 2) i) * (b v : Fin n → ZMod 2) j := by
    change (∑ p : ι × ι,
        α p • outerProductWord (b p.1 : Fin n → ZMod 2) (b p.2 : Fin n → ZMod 2)) (i, j) = _
    simp only [Finset.sum_apply, Pi.smul_apply, outerProductWord_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hbij : Function.Bijective toProduct := by
    refine ⟨fun α β hαβ ↦ ?_, fun x ↦ ?_⟩
    · ext ⟨u, v⟩
      have hrow_φ (γ : ι × ι → ZMod 2) (i : Fin n) :
          φ (fun j ↦ (toProduct γ : Fin n × Fin n → ZMod 2) (i, j)) v =
            ∑ u' : ι, γ (u', v) * (b u' : Fin n → ZMod 2) i := by
        have hfun : (fun j ↦ (toProduct γ : Fin n × Fin n → ZMod 2) (i, j)) =
            fun j ↦ ∑ v' : ι,
              (∑ u' : ι, γ (u', v') * (b u' : Fin n → ZMod 2) i) * (b v' : Fin n → ZMod 2) j := by
          ext j
          exact htoProduct_apply γ i j
        rw [hfun, hφ_basis]
      have hcol_eq :
          (fun i ↦ ∑ u' : ι, α (u', v) * (b u' : Fin n → ZMod 2) i) =
            fun i ↦ ∑ u' : ι, β (u', v) * (b u' : Fin n → ZMod 2) i := by
        ext i
        rw [← hrow_φ α i, ← hrow_φ β i, hαβ]
      simpa only [hφ_basis] using congrFun (congrArg φ hcol_eq) u
    · let colCoord (v : ι) : Fin n → ZMod 2 :=
        fun i ↦ φ (fun j ↦ x.1 (i, j)) v
      have hcolCoord_mem (v : ι) : colCoord v ∈ C := by
        let φv : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj v).comp φ
        have hdecomp : colCoord v =
            ∑ k : Fin n, φv (Pi.single k 1) • (fun i ↦ x.1 (i, k)) := by
          ext i
          have hrow_sum : (fun j ↦ x.1 (i, j)) =
              ∑ k : Fin n, x.1 (i, k) • Pi.single k (1 : ZMod 2) := by
            ext j
            simp [Pi.single_apply]
          change φv (fun j ↦ x.1 (i, j)) =
            (∑ k : Fin n, φv (Pi.single k 1) • (fun i' ↦ x.1 (i', k))) i
          rw [hrow_sum, map_sum]
          simp [Finset.sum_apply, mul_comm]
        rw [hdecomp]
        exact C.sum_mem fun k _ ↦ C.smul_mem _ ((mem_productCode_iff.mp x.2).2 k)
      let α : ι × ι → ZMod 2 := fun p ↦ φ (colCoord p.2) p.1
      refine ⟨α, Subtype.ext ?_⟩
      ext ⟨i, j⟩
      rw [htoProduct_apply]
      have hcol_expand (v : ι) :
          ∑ u : ι, α (u, v) * (b u : Fin n → ZMod 2) i = colCoord v i :=
        hφ_mem (hcolCoord_mem v) i
      simp_rw [hcol_expand]
      exact hφ_mem ((mem_productCode_iff.mp x.2).1 i) j
  rw [← (LinearEquiv.ofBijective toProduct hbij).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Module.finrank_eq_card_basis b, sq]

/-- **Product-code minimum distance theorem**: for any nonzero binary linear component code
$C \le \mathbb{F}_2^n$, the minimum Hamming distance of the product code `productCode C` is
$d_{\mathrm{GPC}} = d_{\mathrm{min}}(C)^2$. -/
theorem hammingMinDist_productCode {C : LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) :
    hammingMinDist (productCode C : Set (Fin n × Fin n → ZMod 2)) =
      (hammingMinDist (C : Set (Fin n → ZMod 2))) ^ 2 := by
  obtain ⟨c, hc, hc0, hcw⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) (toAddSubgroup_ne_bot hC)
  rw [Submodule.coe_toAddSubgroup] at hcw
  have hcd_pos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  have hpc_mem : outerProductWord c c ∈ productCode C := outerProductWord_mem_productCode hc hc
  have hpc_norm : hammingNorm (outerProductWord c c) =
      (hammingMinDist (C : Set (Fin n → ZMod 2))) ^ 2 := by
    rw [hammingNorm_outerProductWord, hcw, sq]
  have hpc_ne : outerProductWord c c ≠ 0 := by
    intro h0
    have : hammingNorm (outerProductWord c c) = 0 := by simp [h0]
    rw [hammingNorm_outerProductWord] at this
    exact (Nat.mul_pos hcd_pos hcd_pos).ne' this
  have hPC_ne : productCode C ≠ ⊥ := by
    intro hbot
    exact hpc_ne (by simpa [hbot] using hpc_mem)
  apply le_antisymm
  · rw [← hpc_norm]
    exact Set.hammingMinDist_le_hammingNorm (productCode C).zero_mem hpc_mem hpc_ne
  · rw [← Submodule.coe_toAddSubgroup (productCode C),
      Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hPC_ne)]
    intro x hx hx0
    have hex_row : ∃ i₀ : Fin n, (fun j ↦ x (i₀, j)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      ext ⟨i, j⟩
      exact congrFun (hall i) j
    obtain ⟨i₀, hi₀⟩ := hex_row
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x (i₀, j) ≠ 0
    have hS_card : hammingMinDist (C : Set (Fin n → ZMod 2)) ≤ S.card :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem (hx.1 i₀) hi₀
    have hcol_ge : ∀ j ∈ S,
        hammingMinDist (C : Set (Fin n → ZMod 2)) ≤ hammingNorm (fun i ↦ x (i, j)) := by
      intro j hj
      have hj0 : (fun i ↦ x (i, j)) ≠ 0 := by
        intro h0
        exact (Finset.mem_filter.mp hj).2 (congrFun h0 i₀)
      exact Set.hammingMinDist_le_hammingNorm C.zero_mem (hx.2 j) hj0
    rw [hammingNorm_prod_eq_sum_cols, sq]
    calc
      hammingMinDist (C : Set (Fin n → ZMod 2)) * hammingMinDist (C : Set (Fin n → ZMod 2))
        ≤ S.card * hammingMinDist (C : Set (Fin n → ZMod 2)) :=
          Nat.mul_le_mul_right _ hS_card
      _ = ∑ _j ∈ S, hammingMinDist (C : Set (Fin n → ZMod 2)) := by
          simp
      _ ≤ ∑ j ∈ S, hammingNorm (fun i ↦ x (i, j)) :=
          Finset.sum_le_sum hcol_ge
      _ ≤ ∑ j : Fin n, hammingNorm (fun i ↦ x (i, j)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Product-code parameters $[N = n^2, K = k^2, d_{\mathrm{GPC}} = d_{\mathrm{min}}^2]$**:
for any nonzero binary $[n, k, d_{\mathrm{min}}]$ linear component code $C$, the 2D product code
`productCode C` has coordinate block length $n^2$, dimension $k^2$, and minimum Hamming distance
$d_{\mathrm{min}}^2$. -/
theorem productCode_parameters {C : LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) :
    Fintype.card (Fin n × Fin n) = n ^ 2 ∧
      Module.finrank (ZMod 2) (productCode C) = (Module.finrank (ZMod 2) C) ^ 2 ∧
      hammingMinDist (productCode C : Set (Fin n × Fin n → ZMod 2)) =
        hammingMinDist (C : Set (Fin n → ZMod 2)) ^ 2 :=
  ⟨by simp [sq], finrank_productCode C, hammingMinDist_productCode hC⟩

/-- Concrete instantiation of `GeneralizedProductCode` on the 2D Product Code with component code
`C : LinearCode (ZMod 2) (Fin n)`, $N = n \cdot n$ variable nodes indexed row-major via
`finProdFinEquiv`, and $M = 2n$ check nodes ($0 \le j < n$ for rows and $n \le j < 2n$ for
columns). -/
@[simps]
def pcGeneralizedProductCode (C : LinearCode (ZMod 2) (Fin n)) :
    GeneralizedProductCode (n * n) (2 * n) n where
  componentCode := C
  phiCV j κ :=
    if hj : j.1 < n then
      finProdFinEquiv (⟨j.1, hj⟩, κ)
    else
      finProdFinEquiv (κ, ⟨j.1 - n, by omega⟩)
  phiCC j κ :=
    if j.1 < n then ⟨κ.1 + n, by omega⟩ else ⟨κ.1, by omega⟩
  partnerSlot j _ :=
    if hj : j.1 < n then ⟨j.1, hj⟩ else ⟨j.1 - n, by omega⟩
  phiCV_injective j κ₁ κ₂ h := by
    dsimp only at h
    split_ifs at h with hj
    · exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
    · exact (Prod.mk.inj (finProdFinEquiv.injective h)).1
  phiCC_ne j κ h := by
    have hval := congrArg Fin.val h
    by_cases hj : j.1 < n <;> simp only [hj, ↓reduceIte] at hval <;> omega
  phiCV_phiCC j κ := by
    by_cases hj : j.1 < n
    · have hnot : ¬ κ.1 + n < n := by omega
      simp [hj, hnot]
    · simp [hj, κ.2]
  phiCC_involutive j κ := by
    ext
    by_cases hj : j.1 < n
    · have hnot : ¬ κ.1 + n < n := by omega
      simp [hj, hnot]
    · simp only [hj, ↓reduceIte, ↓reduceDIte, κ.2]
      omega
  partnerSlot_involutive j κ := by
    ext
    by_cases hj : j.1 < n
    · have hnot : ¬ κ.1 + n < n := by omega
      simp [hj, hnot]
    · simp [hj, κ.2]
  surjective_phiCV v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine ⟨⟨a.1, by omega⟩, b, ?_⟩
    simp only [a.2, ↓reduceDIte, Fin.eta]
  phiCV_eq_iff j₁ κ₁ j₂ κ₂ h := by
    by_cases hj₁ : j₁.1 < n <;> by_cases hj₂ : j₂.1 < n <;>
      simp only [hj₁, hj₂, ↓reduceDIte, ↓reduceIte] at h ⊢
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      exact Or.inl ⟨Fin.ext (Fin.mk.inj h1), h2⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      have hv1 : j₁.1 = κ₂.1 := Fin.mk.inj h1
      have hv2 : κ₁.1 = j₂.1 - n := Fin.mk.inj h2
      exact Or.inr ⟨Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      have hv1 : κ₁.1 = j₂.1 := Fin.mk.inj h1
      have hv2 : j₁.1 - n = κ₂.1 := Fin.mk.inj h2
      exact Or.inr ⟨Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      have hv2 : j₁.1 - n = j₂.1 - n := Fin.mk.inj h2
      exact Or.inl ⟨Fin.ext (by omega), h1⟩

/-- Membership of a flattened word `y : Fin (n * n) → ZMod 2` in `(pcGeneralizedProductCode C).code`
is equivalent to membership of the unflattened 2D array `y ∘ finProdFinEquiv` in `productCode C`. -/
@[grind =]
theorem mem_pcGeneralizedProductCode_iff {C : LinearCode (ZMod 2) (Fin n)}
    {y : Fin (n * n) → ZMod 2} :
    y ∈ (pcGeneralizedProductCode C).code ↔ y ∘ finProdFinEquiv ∈ productCode C := by
  rw [GeneralizedProductCode.mem_code_iff, mem_productCode_iff]
  constructor
  · intro hy
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [i.2, Function.comp_def] using hy ⟨i.1, by omega⟩
    · have hnot : ¬ j.1 + n < n := by omega
      simpa [hnot, Function.comp_def] using hy ⟨j.1 + n, by omega⟩
  · rintro ⟨hrows, hcols⟩ j
    by_cases hj : j.1 < n
    · simpa [hj, Function.comp_def] using hrows ⟨j.1, hj⟩
    · simpa [hj, Function.comp_def] using hcols ⟨j.1 - n, by omega⟩

/-- Membership of a flattened 2D array `x ∘ finProdFinEquiv.symm` in
`(pcGeneralizedProductCode C).code` is equivalent to `x ∈ productCode C`. -/
@[grind =]
theorem comp_finProdFinEquiv_symm_mem_pcGeneralizedProductCode_iff
    {C : LinearCode (ZMod 2) (Fin n)} {x : Fin n × Fin n → ZMod 2} :
    x ∘ finProdFinEquiv.symm ∈ (pcGeneralizedProductCode C).code ↔ x ∈ productCode C := by
  rw [mem_pcGeneralizedProductCode_iff]
  have hcomp : (x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = x := by
    ext p
    simp
  rw [hcomp]

/-- `(pcGeneralizedProductCode C).code` is the coordinate reindexing of `productCode C` along
`finProdFinEquiv.symm`. -/
theorem pcGeneralizedProductCode_code_eq_reindex (C : LinearCode (ZMod 2) (Fin n)) :
    (pcGeneralizedProductCode C).code = reindex (productCode C) finProdFinEquiv.symm := by
  ext y
  rw [mem_pcGeneralizedProductCode_iff, mem_reindex]
  constructor
  · intro hy
    exact ⟨y ∘ finProdFinEquiv, hy, fun v ↦ congrArg y (finProdFinEquiv.apply_symm_apply v)⟩
  · rintro ⟨x, hx, hxy⟩
    have heq : y ∘ finProdFinEquiv = x := by
      ext p
      simpa using (hxy (finProdFinEquiv p)).symm
    rwa [heq]

/-- For any nonzero binary linear component code $C \le \mathbb{F}_2^n$, the block code of
`pcGeneralizedProductCode C` has dimension $k^2$ and minimum Hamming distance
$d_{\mathrm{min}}(C)^2$. -/
theorem pcGeneralizedProductCode_parameters {C : LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) :
    Module.finrank (ZMod 2) (pcGeneralizedProductCode C).code = (Module.finrank (ZMod 2) C) ^ 2 ∧
      hammingMinDist ((pcGeneralizedProductCode C).code : Set (Fin (n * n) → ZMod 2)) =
        hammingMinDist (C : Set (Fin n → ZMod 2)) ^ 2 := by
  rw [pcGeneralizedProductCode_code_eq_reindex, finrank_reindex, hammingMinDist_reindex]
  exact ⟨finrank_productCode C, hammingMinDist_productCode hC⟩

/-- 1-indexed check-to-variable mapping $\phi_{\mathrm{cv}}(j, \kappa)$ for a Product Code with
component length $n$, where rows are indexed by $1 \le j \le n$, columns by $n + 1 \le j \le 2n$,
and incident positions by $1 \le \kappa \le n$. -/
def pcPhiCV (n j κ : ℕ) : ℕ :=
  if j ≤ n then (j - 1) * n + κ else (κ - 1) * n + j - n

/-- Defining equation for `pcPhiCV`. -/
theorem pcPhiCV_def (n j κ : ℕ) :
    pcPhiCV n j κ = if j ≤ n then (j - 1) * n + κ else (κ - 1) * n + j - n := rfl

/-- 1-indexed check-to-check mapping $\phi_{\mathrm{cc}}(j, \kappa)$ for a Product Code with
component length $n$. -/
def pcPhiCC (n j κ : ℕ) : ℕ :=
  if j ≤ n then κ + n else κ

/-- Defining equation for `pcPhiCC`. -/
theorem pcPhiCC_def (n j κ : ℕ) :
    pcPhiCC n j κ = if j ≤ n then κ + n else κ := rfl

/-- Compatibility between 0-indexed `(pcGeneralizedProductCode C).phiCV` and 1-indexed `pcPhiCV`. -/
theorem pcGeneralizedProductCode_phiCV_val_add_one (C : LinearCode (ZMod 2) (Fin n))
    (j : Fin (2 * n)) (κ : Fin n) :
    ((pcGeneralizedProductCode C).phiCV j κ).1 + 1 = pcPhiCV n (j.1 + 1) (κ.1 + 1) := by
  rw [pcGeneralizedProductCode_phiCV, pcPhiCV_def]
  by_cases hj : j.1 < n
  · have hle : j.1 + 1 ≤ n := by omega
    simp only [hj, ↓reduceDIte, hle, ↓reduceIte, finProdFinEquiv_apply_val, Nat.add_sub_cancel]
    have hmul : n * j.1 = j.1 * n := Nat.mul_comm n j.1
    omega
  · have hnot_le : ¬ j.1 + 1 ≤ n := by omega
    simp only [hj, ↓reduceDIte, hnot_le, ↓reduceIte, finProdFinEquiv_apply_val, Nat.add_sub_cancel]
    have hmul : n * κ.1 = κ.1 * n := Nat.mul_comm n κ.1
    omega

/-- Compatibility between 0-indexed `(pcGeneralizedProductCode C).phiCC` and 1-indexed `pcPhiCC`. -/
theorem pcGeneralizedProductCode_phiCC_val_add_one (C : LinearCode (ZMod 2) (Fin n))
    (j : Fin (2 * n)) (κ : Fin n) :
    ((pcGeneralizedProductCode C).phiCC j κ).1 + 1 = pcPhiCC n (j.1 + 1) (κ.1 + 1) := by
  rw [pcGeneralizedProductCode_phiCC, pcPhiCC_def]
  by_cases hj : j.1 < n
  · have hle : j.1 + 1 ≤ n := by omega
    simp only [hj, ↓reduceIte, hle]
    omega
  · have hnot_le : ¬ j.1 + 1 ≤ n := by omega
    simp only [hj, ↓reduceIte, hnot_le]

/-- For a row check node $j \le n$ and incident index $\kappa$,
$\phi_{\mathrm{cv}}(j, \kappa) = (j - 1)n + \kappa$. -/
theorem pcPhiCV_of_le {n j κ : ℕ} (hj : j ≤ n) :
    pcPhiCV n j κ = (j - 1) * n + κ := by
  simp [pcPhiCV_def, hj]

/-- For a row check node $j \le n$ and incident index $\kappa$,
$\phi_{\mathrm{cc}}(j, \kappa) = \kappa + n$. -/
theorem pcPhiCC_of_le {n j κ : ℕ} (hj : j ≤ n) :
    pcPhiCC n j κ = κ + n := by
  simp [pcPhiCC_def, hj]

/-- For a column check node $j > n$ and incident index $\kappa$,
$\phi_{\mathrm{cv}}(j, \kappa) = (\kappa - 1)n + j - n$. -/
theorem pcPhiCV_of_gt {n j κ : ℕ} (hj : n < j) :
    pcPhiCV n j κ = (κ - 1) * n + j - n := by
  simp [pcPhiCV_def, not_le.mpr hj]

/-- For a column check node $j > n$ and incident index $\kappa$,
$\phi_{\mathrm{cc}}(j, \kappa) = \kappa$. -/
theorem pcPhiCC_of_gt {n j κ : ℕ} (hj : n < j) :
    pcPhiCC n j κ = κ := by
  simp [pcPhiCC_def, not_le.mpr hj]

/-- Every valid Product Code check node $1 \le j \le 2n$ and incident coordinate
$1 \le \kappa \le n$ maps under `pcPhiCV` to a variable node index in $\{1, \ldots, n^2\}$. -/
theorem pcPhiCV_mem_Icc {n j κ : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2 * n)
    (hκ₁ : 1 ≤ κ) (hκ₂ : κ ≤ n) :
    1 ≤ pcPhiCV n j κ ∧ pcPhiCV n j κ ≤ n ^ 2 := by
  rw [pcPhiCV_def, sq]
  split_ifs with hle
  · constructor
    · omega
    · calc
        (j - 1) * n + κ ≤ (n - 1) * n + n :=
          Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) hκ₂
        _ = n * n := by
          have hn : 1 ≤ n := by omega
          zify [hn]
          ring
  · constructor
    · omega
    · have hjn : j - n ≤ n := by omega
      calc
        (κ - 1) * n + j - n = (κ - 1) * n + (j - n) := by omega
        _ ≤ (n - 1) * n + n :=
          Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) hjn
        _ = n * n := by
          have hn : 1 ≤ n := by omega
          zify [hn]
          ring

/-- Every valid Product Code check node $j$ and incident coordinate $1 \le \kappa \le n$
maps under `pcPhiCC` to a partner check node in $\{1, \ldots, 2n\}$ distinct from $j$. -/
theorem pcPhiCC_mem_Icc_and_ne {n j κ : ℕ}
    (hκ₁ : 1 ≤ κ) (hκ₂ : κ ≤ n) :
    1 ≤ pcPhiCC n j κ ∧ pcPhiCC n j κ ≤ 2 * n ∧ pcPhiCC n j κ ≠ j := by
  rw [pcPhiCC_def]
  split_ifs with hle <;> omega

/-- Partner-CN incidence compatibility for Product Codes (row case): for a row check node
$j \le n$ and position $1 \le \kappa$, its partner column check node
$j' = \phi_{\mathrm{cc}}(j, \kappa) = \kappa + n$ meets the exact same variable node at position
$j$, and reflects back to $j$. -/
theorem pcPhiCV_pcPhiCC_row {n j κ : ℕ} (hj : j ≤ n) (hκ₁ : 1 ≤ κ) :
    pcPhiCV n (pcPhiCC n j κ) j = pcPhiCV n j κ ∧
      pcPhiCC n (pcPhiCC n j κ) j = j := by
  have hgt : n < κ + n := by omega
  rw [pcPhiCC_of_le hj, pcPhiCV_of_gt hgt, pcPhiCV_of_le hj, pcPhiCC_of_gt hgt]
  refine ⟨?_, rfl⟩
  omega

/-- Partner-CN incidence compatibility for Product Codes (column case): for a column check node
$n < j$ and position $\kappa \le n$, its partner row check node
$j' = \phi_{\mathrm{cc}}(j, \kappa) = \kappa$ meets the exact same variable node at position
$j - n$, and reflects back to $j$. -/
theorem pcPhiCV_pcPhiCC_col {n j κ : ℕ} (hj₁ : n < j) (hκ₂ : κ ≤ n) :
    pcPhiCV n (pcPhiCC n j κ) (j - n) = pcPhiCV n j κ ∧
      pcPhiCC n (pcPhiCC n j κ) (j - n) = j := by
  rw [pcPhiCC_of_gt hj₁, pcPhiCV_of_le hκ₂, pcPhiCV_of_gt hj₁, pcPhiCC_of_le hκ₂]
  refine ⟨?_, ?_⟩ <;> omega

/-- Concrete verification of the $n = 4$ Product Code Tanner-graph incidence mappings: row check
nodes $1, \ldots, 4$ and column check nodes $5, \ldots, 8$ connect across the $16$ variable nodes
$1, \ldots, 16$. -/
theorem pcPhiCV_fig1_examples :
    pcPhiCV 4 1 1 = 1 ∧ pcPhiCV 4 1 4 = 4 ∧
    pcPhiCV 4 3 2 = 10 ∧ pcPhiCV 4 4 4 = 16 ∧
    pcPhiCV 4 5 3 = 9 ∧ pcPhiCV 4 7 3 = 11 ∧
    pcPhiCC 4 3 2 = 6 ∧ pcPhiCC 4 6 3 = 3 := by
  decide

/-- Rate $R = 2\frac{k}{n} - 1$ of a **Staircase Code (SCC)** constructed from an $[n, k]$
component code. -/
noncomputable def sccRate (k n : ℕ) : ℝ :=
  2 * ((k : ℝ) / (n : ℝ)) - 1

/-- Defining equation for `sccRate`. -/
theorem sccRate_def (k n : ℕ) : sccRate k n = 2 * ((k : ℝ) / (n : ℝ)) - 1 := rfl

/-- Expression of the staircase-code rate `sccRate k n` in terms of the component rate
`codeRate k n`. -/
theorem sccRate_eq_two_mul_codeRate_sub_one (k n : ℕ) :
    sccRate k n = 2 * codeRate k n - 1 := rfl

/-- Check-to-check mapping $\phi_{\mathrm{cc}}(j, \kappa)$ for a **Staircase Code** with buffer
half-width $\omega = n / 2$, expressed over $\mathbb{Z}$ so that the first staircase block
$x = \lfloor (j - 1)/\omega \rfloor = 0$ indexes cleanly into the nonpositive virtual
initialization buffer without natural-number subtraction truncation. -/
def sccPhiCC (ω j κ : ℤ) : ℤ :=
  let x := (j - 1) / ω
  if κ ≤ ω then (x - 1) * ω + κ else (x + 1) * ω + κ - ω

/-- Defining equation for `sccPhiCC`. -/
theorem sccPhiCC_def (ω j κ : ℤ) :
    sccPhiCC ω j κ =
      let x := (j - 1) / ω
      if κ ≤ ω then (x - 1) * ω + κ else (x + 1) * ω + κ - ω := rfl

/-- Check-to-variable mapping $\phi_{\mathrm{cv}}(j, \kappa)$ for a **Staircase Code** with buffer
half-width $\omega = n / 2$. -/
def sccPhiCV (ω j κ : ℤ) : ℤ :=
  let y := (j - 1) % ω
  if κ ≤ ω then y - ω + ω * sccPhiCC ω j κ + 1 else ω * (j - 1) + κ - ω

/-- Defining equation for `sccPhiCV`. -/
theorem sccPhiCV_def (ω j κ : ℤ) :
    sccPhiCV ω j κ =
      let y := (j - 1) % ω
      if κ ≤ ω then y - ω + ω * sccPhiCC ω j κ + 1 else ω * (j - 1) + κ - ω := rfl

/-- **Staircase-code zipper transpose involution for `sccPhiCC`**: for any buffer half-width
$\omega > 0$, row check node $j$, and real-buffer column $1 \le c \le \omega$ (incident index
$\kappa = \omega + c > \omega$), the partner check node $j' = \phi_{\mathrm{cc}}(j, \omega + c)$ in
the next staircase block maps back at virtual-buffer column $\kappa' = ((j - 1) \bmod \omega) + 1$
to $j$. -/
theorem sccPhiCC_transpose {ω j c : ℤ} (hω : 0 < ω) (hc₁ : 1 ≤ c) (hc₂ : c ≤ ω) :
    sccPhiCC ω (sccPhiCC ω j (ω + c)) (((j - 1) % ω) + 1) = j := by
  have hnot_le : ¬ ω + c ≤ ω := by omega
  have hj' : sccPhiCC ω j (ω + c) = ((j - 1) / ω + 1) * ω + c := by
    rw [sccPhiCC_def]
    simp only [hnot_le, ↓reduceIte]
    ring
  have hy_nonneg : 0 ≤ (j - 1) % ω := Int.emod_nonneg (j - 1) hω.ne'
  have hy_lt : (j - 1) % ω < ω := Int.emod_lt_of_pos (j - 1) hω
  have hκ'_le : ((j - 1) % ω) + 1 ≤ ω := by omega
  have hdiv : (sccPhiCC ω j (ω + c) - 1) / ω = (j - 1) / ω + 1 := by
    have hrewrite : sccPhiCC ω j (ω + c) - 1 = (c - 1) + ((j - 1) / ω + 1) * ω := by
      rw [hj']; ring
    rw [hrewrite, Int.add_mul_ediv_right _ _ hω.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [sccPhiCC_def]
  simp only [hκ'_le, ↓reduceIte, hdiv]
  have hdiv_mod := Int.mul_ediv_add_emod (j - 1) ω
  linarith

/-- **Staircase-code zipper transpose variable-node incidence identity for `sccPhiCV`**: the
real-buffer variable node $\phi_{\mathrm{cv}}(j, \omega + c)$ of check node $j$ at column
$1 \le c \le \omega$ coincides with the virtual-buffer variable node of partner check node
$j' = \phi_{\mathrm{cc}}(j, \omega + c)$ at column $\kappa' = ((j - 1) \bmod \omega) + 1$. -/
theorem sccPhiCV_transpose {ω j c : ℤ} (hω : 0 < ω) (hc₁ : 1 ≤ c) (hc₂ : c ≤ ω) :
    sccPhiCV ω (sccPhiCC ω j (ω + c)) (((j - 1) % ω) + 1) =
      sccPhiCV ω j (ω + c) := by
  have hnot_le : ¬ ω + c ≤ ω := by omega
  have hj' : sccPhiCC ω j (ω + c) = ((j - 1) / ω + 1) * ω + c := by
    rw [sccPhiCC_def]
    simp only [hnot_le, ↓reduceIte]
    ring
  have hy_nonneg : 0 ≤ (j - 1) % ω := Int.emod_nonneg (j - 1) hω.ne'
  have hy_lt : (j - 1) % ω < ω := Int.emod_lt_of_pos (j - 1) hω
  have hκ'_le : ((j - 1) % ω) + 1 ≤ ω := by omega
  have hmod : (sccPhiCC ω j (ω + c) - 1) % ω = c - 1 := by
    have hrewrite : sccPhiCC ω j (ω + c) - 1 = (c - 1) + ((j - 1) / ω + 1) * ω := by
      rw [hj']; ring
    rw [hrewrite, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [sccPhiCV_def]
  simp only [hκ'_le, ↓reduceIte, hmod, sccPhiCC_transpose hω hc₁ hc₂]
  rw [sccPhiCV_def]
  simp only [hnot_le, ↓reduceIte]
  ring

/-- Concrete verification of the $[n = 4, k = 3]$ Staircase Code rate ($R = 1 / 2$) and
generalized Tanner-graph connections ($\omega = 2$): check node $3$ connects to virtual bits
$(1, 3)$ and real bits $(5, 6)$, check node $4$ connects to virtual bits $(2, 4)$ and real bits
$(7, 8)$, check node $5$ connects to virtual bits $(5, 7)$ and real bits $(9, 10)$, and check node
$6$ connects to virtual bits $(6, 8)$ and real bits $(11, 12)$. -/
theorem scc_fig2_tanner_connections :
    sccRate 3 4 = 1 / 2 ∧
    (sccPhiCV 2 3 1, sccPhiCV 2 3 2, sccPhiCV 2 3 3, sccPhiCV 2 3 4) = (1, 3, 5, 6) ∧
    (sccPhiCV 2 4 1, sccPhiCV 2 4 2, sccPhiCV 2 4 3, sccPhiCV 2 4 4) = (2, 4, 7, 8) ∧
    (sccPhiCV 2 5 1, sccPhiCV 2 5 2, sccPhiCV 2 5 3, sccPhiCV 2 5 4) = (5, 7, 9, 10) ∧
    (sccPhiCV 2 6 1, sccPhiCV 2 6 2, sccPhiCV 2 6 3, sccPhiCV 2 6 4) = (6, 8, 11, 12) := by
  refine ⟨by norm_num [sccRate_def], ?_⟩
  decide

end ProductAndStaircaseCodes

end Papers.arxiv_2607_13719
