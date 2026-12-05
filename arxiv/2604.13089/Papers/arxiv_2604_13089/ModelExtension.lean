module

public import Papers.arxiv_2604_13089.NonstandardModel
public import Papers.arxiv_2604_13089.HyperbolicTreeIsometry
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Semantics
public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Nat

/-!
# First-Order Language of Nonstandard Real Superstructures and Elementary Transfer

This module formalizes the first-order language and elementary transfer infrastructure for
Alexander Shnirelman's paper *On the Structure of Asymptotic Space of the Lobachevsky Plane*
(`arXiv:2604.13089v1`, Sections 4.5 and 5):
- **First-order language $\mathcal{L}$ (`nonstandardRealLanguage`)**: the language of ordered fields
  expanded by constants for every standard real $r \in \mathbb{R}$ and function symbols for
  ${}^*\exp$, ${}^*\log$, ${}^*\cos$, ${}^*\cosh$, and ${}^*\sinh$.
- **Elementary embedding preservation (`elementaryEmbedding_map_*`)**: preservation of
  `NonstandardRealExt` operations, `ArchimedeanClass.mk`, `archClassOf`, `stdPart`, and
  `circleStdPart` along elementary $\mathcal{L}$-embeddings.
- **Structure transfer (`nonstandardRealExtDataOfElementaryEmbedding`)**: transferring
  `LinearOrder`, `Field`, `IsOrderedRing`, and `NonstandardRealExt` from $K$ onto any elementary
  $\mathcal{L}$-extension $M$.

## Main declarations

- `Papers.«arxiv-2604.13089».nonstandardRealLanguage`,
  `Papers.«arxiv-2604.13089».nonstandardRealStructure`: first-order language $\mathcal{L}$ of
  nonstandard real superstructures and its canonical `Structure`.
- `Papers.«arxiv-2604.13089».elementaryEmbedding_map_toReal`,
  `Papers.«arxiv-2604.13089».elementaryEmbedding_map_archimedeanClassMk`,
  `Papers.«arxiv-2604.13089».elementaryEmbedding_map_stdPart`: preservation of nonstandard
  invariants under elementary embeddings.
- `Papers.«arxiv-2604.13089».nonstandardRealExtDataOfElementaryEmbedding`: transfer of
  `NonstandardRealExt` along an elementary $\mathcal{L}$-embedding.

## Source correspondence

- `main.tex`, Section 4.5 (`main.tex:577–600`, Theorem 4.2 at line
  593) and Section 5 (`(5.1)–(5.9)`, `main.tex:628–695`).
-/

@[expose] public section

universe u

open ArchimedeanClass Ordinal Cardinal Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

/-! ### First-Order Language $\mathcal{L}$ of Nonstandard Real Superstructures -/

/-- Constant symbols of `nonstandardRealLanguage`: one constant for every standard real
$r \in \mathbb{R}$. -/
inductive NonstandardRealConst : Type
  | realConst (r : ℝ)

/-- Function symbols of `nonstandardRealLanguage`: unary negation, inversion, and transferred
analytic functions, plus binary addition and multiplication. -/
inductive NonstandardRealFunc : ℕ → Type
  | neg : NonstandardRealFunc 1
  | inv : NonstandardRealFunc 1
  | starExp : NonstandardRealFunc 1
  | starLog : NonstandardRealFunc 1
  | starCos : NonstandardRealFunc 1
  | starCosh : NonstandardRealFunc 1
  | starSinh : NonstandardRealFunc 1
  | add : NonstandardRealFunc 2
  | mul : NonstandardRealFunc 2

/-- Relation symbols of `nonstandardRealLanguage`: weak and strict order relations `≤` and `<`. -/
inductive NonstandardRealRel : ℕ → Type
  | le : NonstandardRealRel 2
  | lt : NonstandardRealRel 2

/-- The first-order language $\mathcal{L}$ (`main.tex:120, 577`) of ordered fields equipped with
standard real constants and nonstandard extensions of $\exp$, $\log$, $\cos$, $\cosh$, and $\sinh$.
-/
@[reducible]
def nonstandardRealLanguage : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => NonstandardRealConst
    | n + 1 => NonstandardRealFunc (n + 1)
  Relations
    | n => NonstandardRealRel n

/-- Canonical `nonstandardRealLanguage.Structure` on any `NonstandardRealExt` field $K$. -/
@[instance_reducible]
noncomputable def nonstandardRealStructure (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] : nonstandardRealLanguage.Structure K where
  funMap {n} f x := match n, f with
    | 0, NonstandardRealConst.realConst r => NonstandardRealExt.toReal r
    | 1, NonstandardRealFunc.neg => -x 0
    | 1, NonstandardRealFunc.inv => (x 0)⁻¹
    | 1, NonstandardRealFunc.starExp => NonstandardRealExt.starExp (x 0)
    | 1, NonstandardRealFunc.starLog => NonstandardRealExt.starLog (x 0)
    | 1, NonstandardRealFunc.starCos => NonstandardRealExt.starCos (x 0)
    | 1, NonstandardRealFunc.starCosh => NonstandardRealExt.starCosh (x 0)
    | 1, NonstandardRealFunc.starSinh => NonstandardRealExt.starSinh (x 0)
    | 2, NonstandardRealFunc.add => x 0 + x 1
    | 2, NonstandardRealFunc.mul => x 0 * x 1
  RelMap {n} r x := match n, r with
    | 2, NonstandardRealRel.le => x 0 ≤ x 1
    | 2, NonstandardRealRel.lt => x 0 < x 1

/-- First-order constant term representing the standard real $r \in \mathbb{R}$. -/
def tReal (r : ℝ) : nonstandardRealLanguage.Term (Fin 3) :=
  Constants.term (NonstandardRealConst.realConst r)

/-- First-order addition term $a + b$ in 3 variables. -/
def tAdd (a b : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2) a b

/-- First-order multiplication term $a \cdot b$ in 3 variables. -/
def tMul (a b : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₂ (NonstandardRealFunc.mul : nonstandardRealLanguage.Functions 2) a b

/-- First-order negation term $-a$ in 3 variables. -/
def tNeg (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.neg : nonstandardRealLanguage.Functions 1) a

/-- First-order multiplicative inverse term $a^{-1}$ in 3 variables. -/
def tInv (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.inv : nonstandardRealLanguage.Functions 1) a

/-- First-order nonstandard exponential term ${}^*\exp(a)$ in 3 variables. -/
def tExp (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.starExp : nonstandardRealLanguage.Functions 1) a

/-- First-order nonstandard logarithm term ${}^*\log(a)$ in 3 variables. -/
def tLog (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.starLog : nonstandardRealLanguage.Functions 1) a

/-- First-order nonstandard cosine term ${}^*\cos(a)$ in 3 variables. -/
def tCos (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.starCos : nonstandardRealLanguage.Functions 1) a

/-- First-order nonstandard hyperbolic cosine term ${}^*\cosh(a)$ in 3 variables. -/
def tCosh (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.starCosh : nonstandardRealLanguage.Functions 1) a

/-- First-order nonstandard hyperbolic sine term ${}^*\sinh(a)$ in 3 variables. -/
def tSinh (a : nonstandardRealLanguage.Term (Fin 3)) : nonstandardRealLanguage.Term (Fin 3) :=
  Functions.apply₁ (NonstandardRealFunc.starSinh : nonstandardRealLanguage.Functions 1) a

/-- First-order formula $a \le b$ in 3 variables. -/
def fLe3 (a b : nonstandardRealLanguage.Term (Fin 3)) :
    nonstandardRealLanguage.Formula (Fin 3) :=
  Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2) a b

/-- First-order formula $a < b$ in 3 variables. -/
def fLt3 (a b : nonstandardRealLanguage.Term (Fin 3)) :
    nonstandardRealLanguage.Formula (Fin 3) :=
  Relations.formula₂ (NonstandardRealRel.lt : nonstandardRealLanguage.Relations 2) a b

theorem fLe3_realize {N : Type*} [nonstandardRealLanguage.Structure N]
    (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → N) :
    (fLe3 a b).Realize v ↔
      Structure.RelMap (L := nonstandardRealLanguage) NonstandardRealRel.le
        ![a.realize v, b.realize v] :=
  Formula.realize_rel₂

theorem fLt3_realize {N : Type*} [nonstandardRealLanguage.Structure N]
    (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → N) :
    (fLt3 a b).Realize v ↔
      Structure.RelMap (L := nonstandardRealLanguage) NonstandardRealRel.lt
        ![a.realize v, b.realize v] :=
  Formula.realize_rel₂

theorem tReal_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (r : ℝ) (v : Fin 3 → M) :
    (tReal r).realize v =
      instM.funMap (n := 0) (NonstandardRealConst.realConst r) Fin.elim0 := by
  rw [tReal, Term.realize_constants, ← funMap_eq_coe_constants]

theorem tAdd_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tAdd a b).realize v = instM.funMap NonstandardRealFunc.add ![a.realize v, b.realize v] :=
  Term.realize_functions_apply₂

theorem tMul_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tMul a b).realize v = instM.funMap NonstandardRealFunc.mul ![a.realize v, b.realize v] :=
  Term.realize_functions_apply₂

theorem tNeg_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tNeg a).realize v = instM.funMap NonstandardRealFunc.neg ![a.realize v] :=
  Term.realize_functions_apply₁

theorem tInv_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tInv a).realize v = instM.funMap NonstandardRealFunc.inv ![a.realize v] :=
  Term.realize_functions_apply₁

theorem tExp_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tExp a).realize v = instM.funMap NonstandardRealFunc.starExp ![a.realize v] :=
  Term.realize_functions_apply₁

theorem tLog_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tLog a).realize v = instM.funMap NonstandardRealFunc.starLog ![a.realize v] :=
  Term.realize_functions_apply₁

theorem tCos_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tCos a).realize v = instM.funMap NonstandardRealFunc.starCos ![a.realize v] :=
  Term.realize_functions_apply₁

theorem tCosh_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tCosh a).realize v = instM.funMap NonstandardRealFunc.starCosh ![a.realize v] :=
  Term.realize_functions_apply₁

theorem tSinh_realize_M {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → M) :
    (tSinh a).realize v = instM.funMap NonstandardRealFunc.starSinh ![a.realize v] :=
  Term.realize_functions_apply₁

/-! ### Elementary Embedding Transfer of Algebraic and Analytic Structure -/

section ElementaryTransfer

attribute [local instance] nonstandardRealStructure

variable {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Every elementary embedding $e : K \hookrightarrow_e[\mathcal{L}] K'$ between two
`NonstandardRealExt` models preserves the ordered-field operations, standard real embedding, and
transferred functions. -/
theorem elementaryEmbedding_map_toReal {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (r : ℝ) :
    e (NonstandardRealExt.toReal (K := K) r) = NonstandardRealExt.toReal (K := K') r :=
  e.map_constants (NonstandardRealConst.realConst r)

theorem elementaryEmbedding_map_zero {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K') :
    e 0 = 0 := by
  rw [← map_zero (NonstandardRealExt.toReal (K := K)), elementaryEmbedding_map_toReal e 0,
    map_zero]

theorem elementaryEmbedding_map_one {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K') :
    e 1 = 1 := by
  rw [← map_one (NonstandardRealExt.toReal (K := K)), elementaryEmbedding_map_toReal e 1,
    map_one]

theorem elementaryEmbedding_map_add {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (x y : K) :
    e (x + y) = e x + e y :=
  e.map_fun (n := 2) (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2) ![x, y]

theorem elementaryEmbedding_map_mul {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (x y : K) :
    e (x * y) = e x * e y :=
  e.map_fun (n := 2) (NonstandardRealFunc.mul : nonstandardRealLanguage.Functions 2) ![x, y]

theorem elementaryEmbedding_map_neg {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (x : K) :
    e (-x) = -e x :=
  e.map_fun (n := 1) (NonstandardRealFunc.neg : nonstandardRealLanguage.Functions 1) ![x]

theorem elementaryEmbedding_map_sub {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (x y : K) :
    e (x - y) = e x - e y := by
  rw [sub_eq_add_neg, elementaryEmbedding_map_add e, elementaryEmbedding_map_neg e,
    ← sub_eq_add_neg]

theorem elementaryEmbedding_map_le {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    {x y : K} :
    e x ≤ e y ↔ x ≤ y :=
  e.map_rel (n := 2) (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2) ![x, y]

theorem elementaryEmbedding_map_lt {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    {x y : K} :
    e x < e y ↔ x < y :=
  e.map_rel (n := 2) (NonstandardRealRel.lt : nonstandardRealLanguage.Relations 2) ![x, y]

theorem elementaryEmbedding_map_abs {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (x : K) :
    e |x| = |e x| := by
  rcases le_total 0 x with hx | hx
  · have hex : 0 ≤ e x := by
      rw [← elementaryEmbedding_map_zero e]
      exact (elementaryEmbedding_map_le e).mpr hx
    rw [abs_of_nonneg hx, abs_of_nonneg hex]
  · have hex : e x ≤ 0 := by
      rw [← elementaryEmbedding_map_zero e]
      exact (elementaryEmbedding_map_le e).mpr hx
    rw [abs_of_nonpos hx, abs_of_nonpos hex, elementaryEmbedding_map_neg e]

theorem elementaryEmbedding_map_starLog {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    (x : K) :
    e (NonstandardRealExt.starLog x) = NonstandardRealExt.starLog (e x) :=
  e.map_fun (n := 1) (NonstandardRealFunc.starLog : nonstandardRealLanguage.Functions 1) ![x]

private lemma elementaryEmbedding_map_nsmul {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K') (n : ℕ) (a : K) :
    e (n • a) = n • e a := by
  induction n with
  | zero => rw [zero_smul, zero_smul, elementaryEmbedding_map_zero e]
  | succ n ih => rw [succ_nsmul, succ_nsmul, elementaryEmbedding_map_add e, ih]

/-- An elementary $\mathcal{L}$-embedding $e : K \hookrightarrow_e K'$ preserves the Archimedean
class relation and maps the finite subring of $K$ into the finite subring of $K'$. -/
theorem elementaryEmbedding_archimedeanClassMk_nonneg {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) :
    0 ≤ ArchimedeanClass.mk (e x) := by
  obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hx
  refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
  have h1 : (1 : K') = e 1 := (elementaryEmbedding_map_one e).symm
  rw [h1, ← elementaryEmbedding_map_abs e, ← elementaryEmbedding_map_abs e,
    ← elementaryEmbedding_map_nsmul e]
  exact (elementaryEmbedding_map_le e).mpr hn

theorem elementaryEmbedding_stdPart {K' : Type*} [LinearOrder K'] [Field K']
    [IsOrderedRing K'] [NonstandardRealExt K']
    (e : K ↪ₑ[nonstandardRealLanguage] K')
    {x : K} (hx : 0 ≤ ArchimedeanClass.mk x) :
    stdPart (e x) = stdPart x := by
  have hex_fin : 0 ≤ ArchimedeanClass.mk (e x) :=
    elementaryEmbedding_archimedeanClassMk_nonneg e hx
  have hdiff_inf : 0 < ArchimedeanClass.mk (x - NonstandardRealExt.toReal (stdPart x)) :=
    NonstandardRealExt.archimedeanClassMk_sub_toReal_stdPart_pos hx
  have he_diff_inf :
      0 < ArchimedeanClass.mk (e x - NonstandardRealExt.toReal (K := K') (stdPart x)) := by
    rw [← elementaryEmbedding_map_toReal e, ← elementaryEmbedding_map_sub e]
    by_contra hnot
    push Not at hnot
    have hle0 : ArchimedeanClass.mk (e (x - NonstandardRealExt.toReal (stdPart x))) = 0 :=
      le_antisymm hnot (elementaryEmbedding_archimedeanClassMk_nonneg e hdiff_inf.le)
    have hpos_mk :
        0 < ArchimedeanClass.mk (e (x - NonstandardRealExt.toReal (stdPart x))) := by
      rw [← not_le]
      change ¬ ArchimedeanClass.mk (e (x - NonstandardRealExt.toReal (stdPart x))) ≤
        ArchimedeanClass.mk 1
      rw [ArchimedeanClass.mk_le_mk]
      rintro ⟨m, hm⟩
      have hdiff_not_le : ¬ ArchimedeanClass.mk (x - NonstandardRealExt.toReal (stdPart x)) ≤
          ArchimedeanClass.mk 1 := not_le.mpr hdiff_inf
      rw [ArchimedeanClass.mk_le_mk] at hdiff_not_le
      push Not at hdiff_not_le
      have hN := hdiff_not_le m
      have h1_eq : (1 : K') = e 1 := (elementaryEmbedding_map_one e).symm
      rw [abs_one, h1_eq, ← elementaryEmbedding_map_abs e,
        ← elementaryEmbedding_map_nsmul e] at hm
      have hm_lt : e (m • |x - NonstandardRealExt.toReal (stdPart x)|) < e 1 := by
        rw [abs_one] at hN
        exact (elementaryEmbedding_map_lt e).mpr hN
      exact hm_lt.not_ge hm
    exact hpos_mk.ne' hle0
  have hst0 : stdPart (e x - NonstandardRealExt.toReal (K := K') (stdPart x)) = 0 :=
    stdPart_eq_zero.mpr he_diff_inf.ne'
  rw [stdPart_sub hex_fin (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _),
    NonstandardRealExt.stdPart_toReal, sub_eq_zero] at hst0
  exact hst0

end ElementaryTransfer

section TransferHelper

attribute [local instance] nonstandardRealStructure

theorem tReal_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (r : ℝ) (v : Fin 3 → K) :
    (tReal r).realize v = NonstandardRealExt.toReal r := by
  simp only [tReal, Term.realize_constants]; rfl

theorem tAdd_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tAdd a b).realize v = a.realize v + b.realize v := by
  simp only [tAdd, Term.realize_functions_apply₂]; rfl

theorem tMul_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tMul a b).realize v = a.realize v * b.realize v := by
  simp only [tMul, Term.realize_functions_apply₂]; rfl

theorem tNeg_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tNeg a).realize v = -(a.realize v) := by
  simp only [tNeg, Term.realize_functions_apply₁]; rfl

theorem tInv_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tInv a).realize v = (a.realize v)⁻¹ := by
  simp only [tInv, Term.realize_functions_apply₁]; rfl

theorem tExp_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tExp a).realize v = NonstandardRealExt.starExp (a.realize v) := by
  simp only [tExp, Term.realize_functions_apply₁]; rfl

theorem tLog_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tLog a).realize v = NonstandardRealExt.starLog (a.realize v) := by
  simp only [tLog, Term.realize_functions_apply₁]; rfl

theorem tCos_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tCos a).realize v = NonstandardRealExt.starCos (a.realize v) := by
  simp only [tCos, Term.realize_functions_apply₁]; rfl

theorem tCosh_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tCosh a).realize v = NonstandardRealExt.starCosh (a.realize v) := by
  simp only [tCosh, Term.realize_functions_apply₁]; rfl

theorem tSinh_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (tSinh a).realize v = NonstandardRealExt.starSinh (a.realize v) := by
  simp only [tSinh, Term.realize_functions_apply₁]; rfl

theorem fLe3_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (fLe3 a b).Realize v ↔ a.realize v ≤ b.realize v := by
  rw [fLe3_realize]; rfl

theorem fLt3_realize_K {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] (a b : nonstandardRealLanguage.Term (Fin 3)) (v : Fin 3 → K) :
    (fLt3 a b).Realize v ↔ a.realize v < b.realize v := by
  rw [fLt3_realize]; rfl

theorem transferFormula3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (φ : nonstandardRealLanguage.Formula (Fin 3))
    (hK : ∀ x y z : K, φ.Realize ![x, y, z]) :
    ∀ x y z : M, φ.Realize ![x, y, z] := by
  let s : nonstandardRealLanguage.Sentence :=
    BoundedFormula.alls (BoundedFormula.relabel (Sum.inr : Fin 3 → Empty ⊕ Fin 3) φ)
  have hsent : K ⊨ s := by
    simp only [s, Sentence.Realize, BoundedFormula.realize_alls, Formula.realize_relabel_sumInr]
    intro xs
    have hxs : xs = ![xs 0, xs 1, xs 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hxs]
    exact hK (xs 0) (xs 1) (xs 2)
  have hM := (e.map_sentence s).mp hsent
  simp only [s, Sentence.Realize, BoundedFormula.realize_alls, Formula.realize_relabel_sumInr] at hM
  intro x y z
  exact hM ![x, y, z]

theorem transferEq3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (t₁ t₂ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K, t₁.realize ![x, y, z] = t₂.realize ![x, y, z]) :
    ∀ x y z : M, t₁.realize ![x, y, z] = t₂.realize ![x, y, z] := by
  have h := transferFormula3 e (t₁.equal t₂) fun x y z ↦
    Formula.realize_equal.mpr (hK x y z)
  exact fun x y z ↦ Formula.realize_equal.mp (h x y z)

theorem transferNe3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (t₁ t₂ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K, t₁.realize ![x, y, z] ≠ t₂.realize ![x, y, z]) :
    ∀ x y z : M, t₁.realize ![x, y, z] ≠ t₂.realize ![x, y, z] := by
  have h := transferFormula3 e (t₁.equal t₂).not fun x y z ↦
    Formula.realize_not.mpr (mt Formula.realize_equal.mp (hK x y z))
  exact fun x y z ↦ mt Formula.realize_equal.mpr (Formula.realize_not.mp (h x y z))

theorem transferNeImpEq3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] ≠ b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] = b₂.realize ![x, y, z]) :
    ∀ x y z : M,
      a₁.realize ![x, y, z] ≠ b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] = b₂.realize ![x, y, z] := by
  have h := transferFormula3 e ((a₁.equal b₁).not.imp (a₂.equal b₂)) fun x y z ↦
    Formula.realize_imp.mpr fun hne ↦
      Formula.realize_equal.mpr
        (hK x y z (mt Formula.realize_equal.mpr (Formula.realize_not.mp hne)))
  exact fun x y z hne ↦
    Formula.realize_equal.mp
      ((Formula.realize_imp.mp (h x y z))
        (Formula.realize_not.mpr (mt Formula.realize_equal.mp hne)))

theorem transferLe3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a b : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K, a.realize ![x, y, z] ≤ b.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.le
        ![a.realize ![x, y, z], b.realize ![x, y, z] ] := by
  have h := transferFormula3 e (fLe3 a b) fun x y z ↦ (fLe3_realize_K a b ![x, y, z]).mpr (hK x y z)
  exact fun x y z ↦ (fLe3_realize a b ![x, y, z]).mp (h x y z)

theorem transferLt3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a b : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K, a.realize ![x, y, z] < b.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.lt
        ![a.realize ![x, y, z], b.realize ![x, y, z] ] := by
  have h := transferFormula3 e (fLt3 a b) fun x y z ↦ (fLt3_realize_K a b ![x, y, z]).mpr (hK x y z)
  exact fun x y z ↦ (fLt3_realize a b ![x, y, z]).mp (h x y z)

theorem transferLeImpLe3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] ≤ b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] ≤ b₂.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.le ![a₁.realize ![x, y, z], b₁.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.le ![a₂.realize ![x, y, z], b₂.realize ![x, y, z] ] := by
  have h := transferFormula3 e ((fLe3 a₁ b₁).imp (fLe3 a₂ b₂)) fun x y z ↦
    Formula.realize_imp.mpr fun h1 ↦
      (fLe3_realize_K _ _ _).mpr (hK x y z ((fLe3_realize_K _ _ _).mp h1))
  exact fun x y z h1 ↦
    (fLe3_realize _ _ _).mp ((Formula.realize_imp.mp (h x y z)) ((fLe3_realize _ _ _).mpr h1))

theorem transferLtImpLt3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] < b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] < b₂.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.lt ![a₁.realize ![x, y, z], b₁.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.lt ![a₂.realize ![x, y, z], b₂.realize ![x, y, z] ] := by
  have h := transferFormula3 e ((fLt3 a₁ b₁).imp (fLt3 a₂ b₂)) fun x y z ↦
    Formula.realize_imp.mpr fun h1 ↦
      (fLt3_realize_K _ _ _).mpr (hK x y z ((fLt3_realize_K _ _ _).mp h1))
  exact fun x y z h1 ↦
    (fLt3_realize _ _ _).mp ((Formula.realize_imp.mp (h x y z)) ((fLt3_realize _ _ _).mpr h1))

theorem transferLtImpEq3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] < b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] = b₂.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.lt ![a₁.realize ![x, y, z], b₁.realize ![x, y, z] ] →
      a₂.realize ![x, y, z] = b₂.realize ![x, y, z] := by
  have h := transferFormula3 e ((fLt3 a₁ b₁).imp (a₂.equal b₂)) fun x y z ↦
    Formula.realize_imp.mpr fun h1 ↦
      Formula.realize_equal.mpr (hK x y z ((fLt3_realize_K _ _ _).mp h1))
  exact fun x y z h1 ↦
    Formula.realize_equal.mp ((Formula.realize_imp.mp (h x y z)) ((fLt3_realize _ _ _).mpr h1))

theorem transferLeLeImpLe3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ a₃ b₃ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] ≤ b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] ≤ b₂.realize ![x, y, z] →
      a₃.realize ![x, y, z] ≤ b₃.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.le ![a₁.realize ![x, y, z], b₁.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.le ![a₂.realize ![x, y, z], b₂.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.le ![a₃.realize ![x, y, z], b₃.realize ![x, y, z] ] := by
  have h := transferFormula3 e ((fLe3 a₁ b₁).imp ((fLe3 a₂ b₂).imp (fLe3 a₃ b₃))) fun x y z ↦
    Formula.realize_imp.mpr fun h1 ↦ Formula.realize_imp.mpr fun h2 ↦
      (fLe3_realize_K _ _ _).mpr
        (hK x y z ((fLe3_realize_K _ _ _).mp h1) ((fLe3_realize_K _ _ _).mp h2))
  exact fun x y z h1 h2 ↦
    (fLe3_realize _ _ _).mp
      ((Formula.realize_imp.mp ((Formula.realize_imp.mp (h x y z))
        ((fLe3_realize _ _ _).mpr h1))) ((fLe3_realize _ _ _).mpr h2))

theorem transferLtLeImpLe3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ a₃ b₃ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] < b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] ≤ b₂.realize ![x, y, z] →
      a₃.realize ![x, y, z] ≤ b₃.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.lt ![a₁.realize ![x, y, z], b₁.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.le ![a₂.realize ![x, y, z], b₂.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.le ![a₃.realize ![x, y, z], b₃.realize ![x, y, z] ] := by
  have h := transferFormula3 e ((fLt3 a₁ b₁).imp ((fLe3 a₂ b₂).imp (fLe3 a₃ b₃))) fun x y z ↦
    Formula.realize_imp.mpr fun h1 ↦ Formula.realize_imp.mpr fun h2 ↦
      (fLe3_realize_K _ _ _).mpr
        (hK x y z ((fLt3_realize_K _ _ _).mp h1) ((fLe3_realize_K _ _ _).mp h2))
  exact fun x y z h1 h2 ↦
    (fLe3_realize _ _ _).mp
      ((Formula.realize_imp.mp ((Formula.realize_imp.mp (h x y z))
        ((fLt3_realize _ _ _).mpr h1))) ((fLe3_realize _ _ _).mpr h2))

theorem transferLtLtImpEq3 {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (a₁ b₁ a₂ b₂ a₃ b₃ : nonstandardRealLanguage.Term (Fin 3))
    (hK : ∀ x y z : K,
      a₁.realize ![x, y, z] < b₁.realize ![x, y, z] →
      a₂.realize ![x, y, z] < b₂.realize ![x, y, z] →
      a₃.realize ![x, y, z] = b₃.realize ![x, y, z]) :
    ∀ x y z : M,
      instM.RelMap NonstandardRealRel.lt ![a₁.realize ![x, y, z], b₁.realize ![x, y, z] ] →
      instM.RelMap NonstandardRealRel.lt ![a₂.realize ![x, y, z], b₂.realize ![x, y, z] ] →
      a₃.realize ![x, y, z] = b₃.realize ![x, y, z] := by
  have h := transferFormula3 e ((fLt3 a₁ b₁).imp ((fLt3 a₂ b₂).imp (a₃.equal b₃))) fun x y z ↦
    Formula.realize_imp.mpr fun h1 ↦ Formula.realize_imp.mpr fun h2 ↦
      Formula.realize_equal.mpr
        (hK x y z ((fLt3_realize_K _ _ _).mp h1) ((fLt3_realize_K _ _ _).mp h2))
  exact fun x y z h1 h2 ↦
    Formula.realize_equal.mp
      ((Formula.realize_imp.mp ((Formula.realize_imp.mp (h x y z))
        ((fLt3_realize _ _ _).mpr h1))) ((fLt3_realize _ _ _).mpr h2))

/-- Bundled ordered-field structure transferred onto an elementary $\mathcal{L}$-extension $M$
along with compatibility equalities for the interpreted operations. -/
structure TransferredOrderedFieldData (M : Type*)
    [instM : nonstandardRealLanguage.Structure M] where
  /-- Transferred linear order on $M$. -/
  instLinearOrder : LinearOrder M
  /-- Transferred field structure on $M$. -/
  instField : Field M
  /-- Transferred ordered-ring compatibility on $M$. -/
  instIsOrderedRing : @IsOrderedRing M instField.toSemiring instLinearOrder.toPartialOrder
  /-- Compatibility of `realConst 0` with `0 : M`. -/
  zero_eq :
    instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 = @Zero.zero M instField.toZero
  /-- Compatibility of `realConst 1` with `1 : M`. -/
  one_eq :
    instM.funMap (NonstandardRealConst.realConst 1) Fin.elim0 = @One.one M instField.toOne
  /-- Compatibility of `add` with `+`. -/
  add_eq :
    ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = @Add.add M instField.toAdd x y
  /-- Compatibility of `mul` with `*`. -/
  mul_eq :
    ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = @Mul.mul M instField.toMul x y
  /-- Compatibility of `neg` with `-`. -/
  neg_eq : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = @Neg.neg M instField.toNeg x
  /-- Compatibility of `inv` with `⁻¹`. -/
  inv_eq : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = @Inv.inv M instField.toInv x
  /-- Compatibility of `le` with `≤`. -/
  le_iff :
    ∀ x y : M, instM.RelMap NonstandardRealRel.le ![x, y] ↔ @LE.le M instLinearOrder.toLE x y
  /-- Compatibility of `lt` with `<`. -/
  lt_iff :
    ∀ x y : M, instM.RelMap NonstandardRealRel.lt ![x, y] ↔ @LT.lt M instLinearOrder.toLT x y

/-- Transfers the `LinearOrder`, `Field`, and `IsOrderedRing` structure from $K$ onto $M$ along
an elementary $\mathcal{L}$-embedding. -/
noncomputable def transferOrderedField (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M) :
    TransferredOrderedFieldData M := by
  let zeroM : M := instM.funMap (n := 0) (NonstandardRealConst.realConst 0) Fin.elim0
  let oneM : M := instM.funMap (n := 0) (NonstandardRealConst.realConst 1) Fin.elim0
  let addM : M → M → M := fun x y ↦ instM.funMap NonstandardRealFunc.add ![x, y]
  let mulM : M → M → M := fun x y ↦ instM.funMap NonstandardRealFunc.mul ![x, y]
  let negM : M → M := fun x ↦ instM.funMap NonstandardRealFunc.neg ![x]
  let invM : M → M := fun x ↦ instM.funMap NonstandardRealFunc.inv ![x]
  let leM : M → M → Prop := fun x y ↦ instM.RelMap NonstandardRealRel.le ![x, y]
  let ltM : M → M → Prop := fun x y ↦ instM.RelMap NonstandardRealRel.lt ![x, y]
  have hadd_assoc : ∀ x y z : M, addM (addM x y) z = addM x (addM y z) := by
    have h := transferEq3 e (tAdd (tAdd (var 0) (var 1)) (var 2))
      (tAdd (var 0) (tAdd (var 1) (var 2))) fun x y z ↦ by
        simp only [tAdd_realize_K, Term.realize_var]; exact add_assoc x y z
    intro x y z
    simpa only [tAdd_realize_M, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using h x y z
  have hadd_comm : ∀ x y : M, addM x y = addM y x := by
    have h := transferEq3 e (tAdd (var 0) (var 1)) (tAdd (var 1) (var 0)) fun x y _ ↦ by
      simp only [tAdd_realize_K, Term.realize_var]; exact add_comm x y
    intro x y
    simpa only [tAdd_realize_M, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h x y x
  have hzero_add : ∀ x : M, addM zeroM x = x := by
    have h := transferEq3 e (tAdd (tReal 0) (var 0)) (var 0) fun x _ _ ↦ by
      simp only [tAdd_realize_K, tReal_realize_K, Term.realize_var, map_zero]; exact zero_add x
    intro x
    simpa only [tAdd_realize_M, tReal_realize_M, Term.realize_var,
      Matrix.cons_val_zero] using h x x x
  have hneg_add_cancel : ∀ x : M, addM (negM x) x = zeroM := by
    have h := transferEq3 e (tAdd (tNeg (var 0)) (var 0)) (tReal 0) fun x _ _ ↦ by
      simp only [tAdd_realize_K, tNeg_realize_K, tReal_realize_K, Term.realize_var, map_zero]
      exact neg_add_cancel x
    intro x
    simpa only [tAdd_realize_M, tNeg_realize_M, tReal_realize_M, Term.realize_var,
      Matrix.cons_val_zero] using h x x x
  have hmul_assoc : ∀ x y z : M, mulM (mulM x y) z = mulM x (mulM y z) := by
    have h := transferEq3 e (tMul (tMul (var 0) (var 1)) (var 2))
      (tMul (var 0) (tMul (var 1) (var 2))) fun x y z ↦ by
        simp only [tMul_realize_K, Term.realize_var]; exact mul_assoc x y z
    intro x y z
    simpa only [tMul_realize_M, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using h x y z
  have hmul_comm : ∀ x y : M, mulM x y = mulM y x := by
    have h := transferEq3 e (tMul (var 0) (var 1)) (tMul (var 1) (var 0)) fun x y _ ↦ by
      simp only [tMul_realize_K, Term.realize_var]; exact mul_comm x y
    intro x y
    simpa only [tMul_realize_M, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h x y x
  have hone_mul : ∀ x : M, mulM oneM x = x := by
    have h := transferEq3 e (tMul (tReal 1) (var 0)) (var 0) fun x _ _ ↦ by
      simp only [tMul_realize_K, tReal_realize_K, Term.realize_var, map_one]; exact one_mul x
    intro x
    simpa only [tMul_realize_M, tReal_realize_M, Term.realize_var,
      Matrix.cons_val_zero] using h x x x
  have hmul_one : ∀ x : M, mulM x oneM = x := fun x ↦ by rw [hmul_comm, hone_mul]
  have hleft_distrib : ∀ x y z : M, mulM x (addM y z) = addM (mulM x y) (mulM x z) := by
    have h := transferEq3 e (tMul (var 0) (tAdd (var 1) (var 2)))
      (tAdd (tMul (var 0) (var 1)) (tMul (var 0) (var 2))) fun x y z ↦ by
        simp only [tMul_realize_K, tAdd_realize_K, Term.realize_var]; exact left_distrib x y z
    intro x y z
    simpa only [tMul_realize_M, tAdd_realize_M, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h x y z
  have hright_distrib : ∀ x y z : M, mulM (addM x y) z = addM (mulM x z) (mulM y z) :=
    fun x y z ↦ by rw [hmul_comm, hleft_distrib, hmul_comm z x, hmul_comm z y]
  have hzero_mul : ∀ x : M, mulM zeroM x = zeroM := by
    have h := transferEq3 e (tMul (tReal 0) (var 0)) (tReal 0) fun x _ _ ↦ by
      simp only [tMul_realize_K, tReal_realize_K, Term.realize_var, map_zero]; exact zero_mul x
    intro x
    simpa only [tMul_realize_M, tReal_realize_M, Term.realize_var,
      Matrix.cons_val_zero] using h x x x
  have hmul_zero : ∀ x : M, mulM x zeroM = zeroM := fun x ↦ by rw [hmul_comm, hzero_mul]
  have hzero_ne_one : zeroM ≠ oneM := by
    have h := transferNe3 e (tReal 0) (tReal 1) fun _ _ _ ↦ by
      simp only [tReal_realize_K, map_zero, map_one]; exact zero_ne_one
    simpa only [tReal_realize_M] using h zeroM zeroM zeroM
  have hmul_inv_cancel : ∀ x : M, x ≠ zeroM → mulM x (invM x) = oneM := by
    have h := transferNeImpEq3 e (var 0) (tReal 0)
      (tMul (var 0) (tInv (var 0))) (tReal 1) fun x _ _ ↦ by
        simp only [tMul_realize_K, tInv_realize_K, tReal_realize_K, Term.realize_var,
          map_zero, map_one]
        exact mul_inv_cancel₀
    intro x hx0
    simpa only [tMul_realize_M, tInv_realize_M, tReal_realize_M, Term.realize_var,
      Matrix.cons_val_zero] using
      h x x x (by simpa only [tReal_realize_M, Term.realize_var, Matrix.cons_val_zero] using hx0)
  have hinv_zero : invM zeroM = zeroM := by
    have h := transferEq3 e (tInv (tReal 0)) (tReal 0) fun _ _ _ ↦ by
      simp only [tInv_realize_K, tReal_realize_K, map_zero]; exact inv_zero
    simpa only [tInv_realize_M, tReal_realize_M] using h zeroM zeroM zeroM
  have hle_refl : ∀ x : M, leM x x := by
    have h := transferLe3 e (var 0) (var 0) fun x _ _ ↦ le_refl x
    exact fun x ↦ h x x x
  have hle_trans : ∀ x y z : M, leM x y → leM y z → leM x z := by
    have h := transferLeLeImpLe3 e (var 0) (var 1) (var 1) (var 2) (var 0) (var 2)
      fun _ _ _ ↦ le_trans
    exact fun x y z hxy hyz ↦ h x y z hxy hyz
  have hle_antisymm : ∀ x y : M, leM x y → leM y x → x = y := by
    have h := transferFormula3 e ((fLe3 (var 0) (var 1)).imp ((fLe3 (var 1) (var 0)).imp
      ((var 0).equal (var 1)))) fun x y _ ↦ by
        simp only [Formula.realize_imp, fLe3_realize_K, Formula.realize_equal, Term.realize_var]
        exact le_antisymm
    intro x y hxy hyx
    have h' := h x y x
    simp only [Formula.realize_imp, fLe3_realize, Formula.realize_equal, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h'
    exact h' hxy hyx
  have hle_total : ∀ x y : M, leM x y ∨ leM y x := by
    have h := transferFormula3 e ((fLe3 (var 0) (var 1)) ⊔ (fLe3 (var 1) (var 0))) fun x y _ ↦ by
      simp only [Formula.realize_sup, fLe3_realize_K, Term.realize_var]
      exact le_total x y
    intro x y
    have h' := h x y x
    simp only [Formula.realize_sup, fLe3_realize, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h'
    exact h'
  have hlt_iff : ∀ x y : M, ltM x y ↔ leM x y ∧ ¬ leM y x := by
    have h := transferFormula3 e ((fLt3 (var 0) (var 1)).iff
      ((fLe3 (var 0) (var 1)) ⊓ (fLe3 (var 1) (var 0)).not)) fun x y _ ↦ by
        simp only [Formula.realize_iff, Formula.realize_inf, Formula.realize_not,
          fLt3_realize_K, fLe3_realize_K, Term.realize_var]
        exact lt_iff_le_not_ge
    intro x y
    have h' := h x y x
    simp only [Formula.realize_iff, Formula.realize_inf, Formula.realize_not,
      fLt3_realize, fLe3_realize, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h'
    exact h'
  classical
  let instLO : LinearOrder M :=
    { le := leM
      lt := ltM
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      lt_iff_le_not_ge := hlt_iff
      toDecidableLE := Classical.decRel _ }
  let instFld : Field M := by
    let instZero : Zero M := ⟨zeroM⟩
    let instAdd : Add M := ⟨addM⟩
    let instNeg : Neg M := ⟨negM⟩
    exact
      { add := addM
        add_assoc := hadd_assoc
        zero := zeroM
        zero_add := hzero_add
        add_zero := fun x ↦ show addM x zeroM = x by rw [hadd_comm, hzero_add]
        sub := fun a b ↦ addM a (negM b)
        sub_eq_add_neg := fun _ _ ↦ rfl
        nsmul := nsmulRec
        nsmul_zero := fun _ ↦ rfl
        nsmul_succ := fun _ _ ↦ rfl
        neg := negM
        zsmul := zsmulRec
        zsmul_zero' := fun _ ↦ rfl
        zsmul_succ' := fun _ _ ↦ rfl
        zsmul_neg' := fun _ _ ↦ rfl
        neg_add_cancel := hneg_add_cancel
        add_comm := hadd_comm
        mul := mulM
        mul_assoc := hmul_assoc
        one := oneM
        one_mul := hone_mul
        mul_one := hmul_one
        zero_mul := hzero_mul
        mul_zero := hmul_zero
        left_distrib := hleft_distrib
        right_distrib := hright_distrib
        mul_comm := hmul_comm
        inv := invM
        exists_pair_ne := ⟨zeroM, oneM, hzero_ne_one⟩
        mul_inv_cancel := hmul_inv_cancel
        inv_zero := hinv_zero
        nnqsmul := _
        qsmul := _ }
  have hadd_le_add_left : ∀ a b c : M, leM a b → leM (addM c a) (addM c b) := by
    have h := transferLeImpLe3 e (var 0) (var 1) (tAdd (var 2) (var 0)) (tAdd (var 2) (var 1))
      fun a b c ↦ by
        simp only [tAdd_realize_K, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        exact fun hab ↦ by linarith
    intro a b c hab
    simpa only [tAdd_realize_M, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using h a b c hab
  have hzero_le_one : leM zeroM oneM := by
    have h := transferLe3 e (tReal 0) (tReal 1) fun _ _ _ ↦ by
      simp only [tReal_realize_K, map_zero, map_one]; exact zero_le_one
    simpa only [tReal_realize_M] using h zeroM zeroM zeroM
  have hmul_le_mul_of_nonneg_left : ∀ a b c : M, leM a b → leM zeroM c →
      leM (mulM c a) (mulM c b) := by
    have h := transferLeLeImpLe3 e (var 0) (var 1) (tReal 0) (var 2)
      (tMul (var 2) (var 0)) (tMul (var 2) (var 1)) fun a b c ↦ by
        simp only [tReal_realize_K, tMul_realize_K, Term.realize_var, map_zero]
        exact fun hab hc ↦ _root_.mul_le_mul_of_nonneg_left hab hc
    intro a b c hab hc
    have hc' : instM.RelMap NonstandardRealRel.le
        ![(tReal 0).realize ![a, b, c],
          (var 2 : nonstandardRealLanguage.Term (Fin 3)).realize ![a, b, c] ] := by
      rw [tReal_realize_M (M := M), Term.realize_var]
      exact hc
    simpa only [tMul_realize_M, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using h a b c hab hc'
  have hmul_le_mul_of_nonneg_right : ∀ a b c : M, leM a b → leM zeroM c →
      leM (mulM a c) (mulM b c) := by
    intro a b c hab hc
    rw [hmul_comm a c, hmul_comm b c]
    exact hmul_le_mul_of_nonneg_left a b c hab hc
  let instOrd : @IsOrderedRing M instFld.toSemiring instLO.toPartialOrder :=
    { add_le_add_left := fun a b hab c ↦ by
        change leM (addM a c) (addM b c)
        rw [hadd_comm a c, hadd_comm b c]
        exact hadd_le_add_left a b c hab
      zero_le_one := hzero_le_one
      mul_le_mul_of_nonneg_left := fun _ hc _ _ hab ↦ hmul_le_mul_of_nonneg_left _ _ _ hab hc
      mul_le_mul_of_nonneg_right := fun _ hc _ _ hab ↦ hmul_le_mul_of_nonneg_right _ _ _ hab hc }
  exact
    { instLinearOrder := instLO
      instField := instFld
      instIsOrderedRing := instOrd
      zero_eq := rfl
      one_eq := rfl
      add_eq := fun _ _ ↦ rfl
      mul_eq := fun _ _ ↦ rfl
      neg_eq := fun _ ↦ rfl
      inv_eq := fun _ ↦ rfl
      le_iff := fun _ _ ↦ Iff.rfl
      lt_iff := fun _ _ ↦ Iff.rfl }

theorem transferStarCosHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    (instLO : LinearOrder M) (instFld : Field M)
    (hle : ∀ x y : M, @LE.le M instLO.toLE x y ↔
      instM.RelMap NonstandardRealRel.le ![x, y])
    (hlt : ∀ x y : M, @LT.lt M instLO.toLT x y ↔
      instM.RelMap NonstandardRealRel.lt ![x, y])
    (htoReal_zero : instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 =
      @Zero.zero M instFld.toZero)
    (htoReal_one : instM.funMap (NonstandardRealConst.realConst 1) Fin.elim0 =
      @One.one M instFld.toOne) :
    (∀ {x y : M}, @LT.lt M instLO.toLT (@Zero.zero M instFld.toZero) x →
      @LE.le M instLO.toLE x y →
      @LE.le M instLO.toLE (instM.funMap NonstandardRealFunc.starLog ![x])
        (instM.funMap NonstandardRealFunc.starLog ![y])) ∧
    instM.funMap NonstandardRealFunc.starCos
      ![instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0] = @One.one M instFld.toOne ∧
    (∀ x : M, @LE.le M instLO.toLE (instM.funMap NonstandardRealFunc.starCos ![x])
      (@One.one M instFld.toOne)) := by
  refine ⟨fun {x y} hx hxy ↦ ?_, ?_, fun x ↦ ?_⟩
  · have h := transferLtLeImpLe3 e (tReal 0) (var 0) (var 0) (var 1)
      (tLog (var 0)) (tLog (var 1)) fun a b _ ↦ by
        simp only [tReal_realize_K, tLog_realize_K, Term.realize_var, map_zero]
        exact fun ha hab ↦ NonstandardRealExt.starLog_le_starLog ha hab
    have hx' : instM.RelMap NonstandardRealRel.lt
        ![(tReal 0).realize ![x, y, x],
          (var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x] ] := by
      rw [tReal_realize_M (M := M), Term.realize_var, htoReal_zero]
      exact (hlt _ _).mp hx
    have hxy' : instM.RelMap NonstandardRealRel.le
        ![(var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x],
          (var 1 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x] ] := by
      rw [Term.realize_var, Term.realize_var]
      exact (hle _ _).mp hxy
    apply (hle _ _).mpr
    simpa only [tLog_realize_M, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h x y x hx' hxy'
  · have h := transferEq3 e (tCos (tReal 0)) (tReal 1) fun _ _ _ ↦ by
      simp only [tCos_realize_K, tReal_realize_K, map_zero, map_one]
      exact NonstandardRealExt.starCos_zero
    have h' := h (@Zero.zero M instFld.toZero) (@Zero.zero M instFld.toZero)
      (@Zero.zero M instFld.toZero)
    simpa only [tCos_realize_M, tReal_realize_M, htoReal_one] using h'
  · have h := transferLe3 e (tCos (var 0)) (tReal 1) fun a _ _ ↦ by
      simp only [tCos_realize_K, tReal_realize_K, Term.realize_var, map_one]
      exact NonstandardRealExt.starCos_le_one a
    have h' := h x x x
    apply (hle _ _).mpr
    simpa only [tCos_realize_M, tReal_realize_M, Term.realize_var, htoReal_one,
      Matrix.cons_val_zero] using h'

end TransferHelper

end Papers.arxiv_2604_13089
