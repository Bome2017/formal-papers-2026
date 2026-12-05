module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the BG-Rank-Refined Five-Core Crank

Shared formal series rings, nonnegativity predicates, Euler and theta series, partition statistics
(BG-rank and integer five-core crank), joint generating functions $\Psi$ and $\Omega$, and the
affine coordinate lattice $\mathcal{A}$ from Section 1–4 of `arXiv:2610.28186`.

## Main declarations

- `SeriesZ`, `SeriesUQ`, `SeriesUZQ`: canonical formal power series rings over $\mathbb{Z}$,
  $\mathbb{Z}[u, u^{-1}]$, and $\mathbb{Z}[u, u^{-1}, z, z^{-1}]$.
- `IsNonnegLaurent`, `IsNonnegZ`, `IsNonnegUQ`, `IsNonnegUZQ`: coefficientwise nonnegativity.
- `eulerE`, `eulerEInv`, `eulerD`, `eulerDInv`, `fiveCyclotomic`: Euler products and $[5]_z$.
- `thetaS`, `thetaSInv`, `thetaU`, `thetaK`, `thetaKernel`, `kernelA`, `kernelA'`, `kernelB`,
  `kernelC`, `kernelE`: theta series and one-factor lattice kernels.
- `bgRank`, `partBgRank`, `contentCount`, `fiveCoreCrank`, `partFiveCoreCrank`, `crankPoly`,
  `jointSeries`, `tenCoreSeries`: partition statistics and generating functions.
- `LatticeA`, `quadQ`, `linL`, `chargeOfA`, `aOfCharge`, `rotRho`, `invT`, `reflIota`,
  `edgeSign`, `negSignCount`, `thetaOfA`, `exceptionalSet`: core coordinate lattice.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`),
  Equations `eq:bg-def`, `eq:crank-def`, `eq:K-def`, `eq:intro-Psi`, `eq:S-D-def`,
  `eq:A-QL`, `eq:charge-map`, `eq:inverse`, `eq:rotation`, `eq:edge-signs`, `eq:Theta-Omega`,
  `eq:general-kernel`, `eq:T`, and Section 5–6 kernel definitions.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Formal series rings and ring embeddings -/

/-- Univariate formal power series over $\mathbb{Z}$, modeling $\mathbb{Z}[[q]]$ or
$\mathbb{Z}[[x]]$. -/
abbrev SeriesZ : Type := PowerSeries ℤ

/-- Formal power series in $q$ with Laurent polynomial coefficients in $u$,
modeling $\mathbb{Z}[u, u^{-1}][[q]]$. -/
abbrev SeriesUQ : Type := PowerSeries (LaurentPolynomial ℤ)

/-- Formal power series in $q$ with bivariate Laurent polynomial coefficients in $u$ (outer) and
$z$ (inner), modeling $\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$. -/
abbrev SeriesUZQ : Type := PowerSeries (LaurentPolynomial (LaurentPolynomial ℤ))

/-- Ring homomorphism lifting $\mathbb{Z}[u, u^{-1}] \to \mathbb{Z}[u, u^{-1}, z, z^{-1}]$
by sending coefficients via `LaurentPolynomial.C` (constants in $z$). -/
noncomputable def laurentUToUZ :
    LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ) :=
  AddMonoidAlgebra.mapRingHom ℤ (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)

/-- Definitional formula for `laurentUToUZ`. -/
lemma laurentUToUZ_def :
    laurentUToUZ =
      AddMonoidAlgebra.mapRingHom ℤ (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) := by rfl

@[simp]
lemma coeff_laurentUToUZ (f : LaurentPolynomial ℤ) (j : ℤ) :
    (laurentUToUZ f).coeff j = LaurentPolynomial.C (f.coeff j) := by
  change (Finsupp.mapRange (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) (map_zero _)
    f.coeff) j = _
  exact Finsupp.mapRange_apply

@[simp]
lemma laurentUToUZ_T (j : ℤ) :
    laurentUToUZ (LaurentPolynomial.T j) = LaurentPolynomial.T j := by
  ext m
  rw [coeff_laurentUToUZ, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

lemma laurentUToUZ_C (a : ℤ) :
    laurentUToUZ (LaurentPolynomial.C a) = LaurentPolynomial.C (LaurentPolynomial.C a) := by
  refine LaurentPolynomial.ext fun m ↦ ?_
  rw [coeff_laurentUToUZ, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
  split_ifs
  · rfl
  · exact map_zero _

/-- Ring homomorphism embedding $\mathbb{Z}[[q]] \hookrightarrow \mathbb{Z}[u, u^{-1}][[q]]$. -/
noncomputable def liftZToUQ : SeriesZ →+* SeriesUQ :=
  PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)

/-- Definitional formula for `liftZToUQ`. -/
lemma liftZToUQ_def :
    liftZToUQ = PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) := by rfl

@[simp]
lemma coeff_liftZToUQ (f : SeriesZ) (n : ℕ) :
    (liftZToUQ f).coeff n = LaurentPolynomial.C (f.coeff n) := by
  simp [liftZToUQ]

@[simp]
lemma liftZToUQ_X : liftZToUQ PowerSeries.X = PowerSeries.X := by
  simp [liftZToUQ]

/-- Ring homomorphism embedding
$\mathbb{Z}[u, u^{-1}][[q]] \hookrightarrow \mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$. -/
noncomputable def liftUQToUZQ : SeriesUQ →+* SeriesUZQ :=
  PowerSeries.map laurentUToUZ

/-- Definitional formula for `liftUQToUZQ`. -/
lemma liftUQToUZQ_def : liftUQToUZQ = PowerSeries.map laurentUToUZ := by rfl

@[simp]
lemma coeff_liftUQToUZQ (F : SeriesUQ) (n : ℕ) :
    (liftUQToUZQ F).coeff n = laurentUToUZ (F.coeff n) := by
  simp [liftUQToUZQ]

@[simp]
lemma liftUQToUZQ_X : liftUQToUZQ PowerSeries.X = PowerSeries.X := by
  simp [liftUQToUZQ]

/-- Ring homomorphism embedding
$\mathbb{Z}[[q]] \hookrightarrow \mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$. -/
noncomputable def liftZToUZQ : SeriesZ →+* SeriesUZQ :=
  liftUQToUZQ.comp liftZToUQ

/-- Definitional formula for `liftZToUZQ`. -/
lemma liftZToUZQ_def : liftZToUZQ = liftUQToUZQ.comp liftZToUQ := by rfl

@[simp]
lemma coeff_liftZToUZQ (f : SeriesZ) (n : ℕ) :
    (liftZToUZQ f).coeff n = LaurentPolynomial.C (LaurentPolynomial.C (f.coeff n)) := by
  simp [liftZToUZQ]

@[simp]
lemma liftZToUZQ_X : liftZToUZQ PowerSeries.X = PowerSeries.X := by
  simp [liftZToUZQ]

/-- Ring homomorphism embedding $\mathbb{Z}[z, z^{-1}] \hookrightarrow
\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$ as constant series in $q$ and $u$. -/
noncomputable def liftLaurentZToUZQ : LaurentPolynomial ℤ →+* SeriesUZQ :=
  (PowerSeries.C : LaurentPolynomial (LaurentPolynomial ℤ) →+* SeriesUZQ).comp
    (LaurentPolynomial.C : LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ))

/-- Definitional formula for `liftLaurentZToUZQ`. -/
lemma liftLaurentZToUZQ_def :
    liftLaurentZToUZQ =
      (PowerSeries.C : LaurentPolynomial (LaurentPolynomial ℤ) →+* SeriesUZQ).comp
        (LaurentPolynomial.C : LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ)) :=
  by rfl

@[simp]
lemma coeff_liftLaurentZToUZQ (p : LaurentPolynomial ℤ) (n : ℕ) :
    (liftLaurentZToUZQ p).coeff n = if n = 0 then LaurentPolynomial.C p else 0 := by
  simp only [liftLaurentZToUZQ, RingHom.comp_apply, PowerSeries.coeff_C]

/-- Extract the coefficient series $[u^J] F(u, q) \in \mathbb{Z}[[q]]$ of $F \in \mathrm{SeriesUQ}$.
-/
noncomputable def coeffU (J : ℤ) (F : SeriesUQ) : SeriesZ :=
  PowerSeries.mk fun n ↦ (F.coeff n).coeff J

/-- Definitional formula for `coeffU`. -/
lemma coeffU_def (J : ℤ) (F : SeriesUQ) :
    coeffU J F = PowerSeries.mk fun n ↦ (F.coeff n).coeff J := by rfl

@[simp]
lemma coeff_coeffU (J : ℤ) (F : SeriesUQ) (n : ℕ) :
    (coeffU J F).coeff n = (F.coeff n).coeff J := by
  simp [coeffU]

/-- Extract the Laurent polynomial coefficient $[q^n u^j] F(u, z, q) \in \mathbb{Z}[z, z^{-1}]$. -/
noncomputable def coeffQU (n : ℕ) (j : ℤ) (F : SeriesUZQ) : LaurentPolynomial ℤ :=
  (F.coeff n).coeff j

/-- Definitional formula for `coeffQU`. -/
lemma coeffQU_def (n : ℕ) (j : ℤ) (F : SeriesUZQ) :
    coeffQU n j F = (F.coeff n).coeff j := by rfl

/-- Extract the integer coefficient $[q^n u^j z^k] F(u, z, q) \in \mathbb{Z}$. -/
noncomputable def coeffQUZ (n : ℕ) (j k : ℤ) (F : SeriesUZQ) : ℤ :=
  ((F.coeff n).coeff j).coeff k

/-- Definitional formula for `coeffQUZ`. -/
lemma coeffQUZ_def (n : ℕ) (j k : ℤ) (F : SeriesUZQ) :
    coeffQUZ n j k F = ((F.coeff n).coeff j).coeff k := by rfl

@[simp]
lemma coeff_coeffQU (n : ℕ) (j k : ℤ) (F : SeriesUZQ) :
    (coeffQU n j F).coeff k = coeffQUZ n j k F := by rfl

/-- Ring involution sending $u \mapsto u^{-1}$ on $\mathbb{Z}[u, u^{-1}][[q]]$. -/
noncomputable def invertU : SeriesUQ →+* SeriesUQ :=
  PowerSeries.map (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom

/-- Definitional formula for `invertU`. -/
lemma invertU_def :
    invertU = PowerSeries.map (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom := by rfl

@[simp]
lemma coeff_invertU (F : SeriesUQ) (n : ℕ) :
    (invertU F).coeff n = LaurentPolynomial.invert (F.coeff n) := by
  simp [invertU]

lemma coeff_coeff_invertU (F : SeriesUQ) (n : ℕ) (j : ℤ) :
    ((invertU F).coeff n).coeff j = (F.coeff n).coeff (-j) := by
  simp [LaurentPolynomial.invert_apply]

@[simp]
lemma invertU_invertU (F : SeriesUQ) : invertU (invertU F) = F := by
  ext n; simp [LaurentPolynomial.involutive_invert (F.coeff n)]

@[simp]
lemma invertU_X : invertU PowerSeries.X = PowerSeries.X := by
  simp [invertU]

@[simp]
lemma invertU_liftZToUQ (f : SeriesZ) : invertU (liftZToUQ f) = liftZToUQ f := by
  ext n; simp

/-- Ring involution sending $z \mapsto z^{-1}$ on $\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$. -/
noncomputable def invertZ : SeriesUZQ →+* SeriesUZQ :=
  PowerSeries.map
    (AddMonoidAlgebra.mapRingHom ℤ
      (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom)

/-- Definitional formula for `invertZ`. -/
lemma invertZ_def :
    invertZ = PowerSeries.map
      (AddMonoidAlgebra.mapRingHom ℤ
        (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom) := by rfl

@[simp]
lemma coeffQU_invertZ (F : SeriesUZQ) (n : ℕ) (j : ℤ) :
    coeffQU n j (invertZ F) = LaurentPolynomial.invert (coeffQU n j F) := by
  simp only [coeffQU, invertZ, PowerSeries.coeff_map]
  change (Finsupp.mapRange (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom (map_zero _)
    (F.coeff n).coeff) j = _
  exact Finsupp.mapRange_apply

/-! ### Coefficientwise nonnegativity predicates -/

/-- A Laurent polynomial $p \in \mathbb{Z}[z, z^{-1}]$ is nonnegative if every coefficient is
$\ge 0$. -/
def IsNonnegLaurent (p : LaurentPolynomial ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ p.coeff k

/-- Definitional characterization of `IsNonnegLaurent`. -/
lemma isNonnegLaurent_def (p : LaurentPolynomial ℤ) :
    IsNonnegLaurent p ↔ ∀ k : ℤ, 0 ≤ p.coeff k := by exact Iff.rfl

@[simp]
lemma isNonnegLaurent_iff {p : LaurentPolynomial ℤ} :
    IsNonnegLaurent p ↔ ∀ k : ℤ, 0 ≤ p.coeff k := by exact Iff.rfl

/-- A formal series $f \in \mathbb{Z}[[q]]$ is nonnegative if every coefficient is $\ge 0$. -/
def IsNonnegZ (f : SeriesZ) : Prop :=
  ∀ n : ℕ, 0 ≤ f.coeff n

/-- Definitional characterization of `IsNonnegZ`. -/
lemma isNonnegZ_def (f : SeriesZ) :
    IsNonnegZ f ↔ ∀ n : ℕ, 0 ≤ f.coeff n := by exact Iff.rfl

@[simp]
lemma isNonnegZ_iff {f : SeriesZ} :
    IsNonnegZ f ↔ ∀ n : ℕ, 0 ≤ f.coeff n := by exact Iff.rfl

/-- A formal series $F \in \mathbb{Z}[u, u^{-1}][[q]]$ is nonnegative if every $[q^n u^j] F \ge 0$.
-/
def IsNonnegUQ (F : SeriesUQ) : Prop :=
  ∀ (n : ℕ) (j : ℤ), 0 ≤ (F.coeff n).coeff j

/-- Definitional characterization of `IsNonnegUQ`. -/
lemma isNonnegUQ_def (F : SeriesUQ) :
    IsNonnegUQ F ↔ ∀ (n : ℕ) (j : ℤ), 0 ≤ (F.coeff n).coeff j := by exact Iff.rfl

@[simp]
lemma isNonnegUQ_iff {F : SeriesUQ} :
    IsNonnegUQ F ↔ ∀ (n : ℕ) (j : ℤ), 0 ≤ (F.coeff n).coeff j := by exact Iff.rfl

/-- A formal series $F \in \mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$ is nonnegative if every
$[q^n u^j z^k] F \ge 0$. -/
def IsNonnegUZQ (F : SeriesUZQ) : Prop :=
  ∀ (n : ℕ) (j k : ℤ), 0 ≤ coeffQUZ n j k F

/-- Definitional characterization of `IsNonnegUZQ`. -/
lemma isNonnegUZQ_def (F : SeriesUZQ) :
    IsNonnegUZQ F ↔ ∀ (n : ℕ) (j k : ℤ), 0 ≤ coeffQUZ n j k F := by exact Iff.rfl

@[simp]
lemma isNonnegUZQ_iff {F : SeriesUZQ} :
    IsNonnegUZQ F ↔ ∀ (n : ℕ) (j k : ℤ), 0 ≤ coeffQUZ n j k F := by exact Iff.rfl

lemma isNonnegUQ_iff_forall_coeffU {F : SeriesUQ} :
    IsNonnegUQ F ↔ ∀ J : ℤ, IsNonnegZ (coeffU J F) := by
  simp only [isNonnegUQ_iff, isNonnegZ_iff, coeff_coeffU]
  exact forall_comm

lemma isNonnegUZQ_iff_forall_coeffQU {F : SeriesUZQ} :
    IsNonnegUZQ F ↔ ∀ (n : ℕ) (j : ℤ), IsNonnegLaurent (coeffQU n j F) := by
  simp only [isNonnegUZQ_iff, isNonnegLaurent_iff, coeff_coeffQU]

/-! ### Cyclotomic polynomial, Euler products, and theta series -/

/-- The fifth cyclotomic polynomial $[5]_z = 1 + z + z^2 + z^3 + z^4 \in \mathbb{Z}[z, z^{-1}]$. -/
noncomputable def fiveCyclotomic : LaurentPolynomial ℤ :=
  1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 +
    LaurentPolynomial.T 3 + LaurentPolynomial.T 4

/-- Definitional formula for `fiveCyclotomic`. -/
lemma fiveCyclotomic_def :
    fiveCyclotomic =
      1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 +
        LaurentPolynomial.T 3 + LaurentPolynomial.T 4 := by rfl

/-- The geometric polynomial $[s]_{z^5} = \sum_{v=0}^{s-1} z^{5v} \in \mathbb{Z}[z, z^{-1}]$. -/
noncomputable def geomZ5 (s : ℕ) : LaurentPolynomial ℤ :=
  ∑ v ∈ Finset.range s, LaurentPolynomial.T (5 * (v : ℤ))

/-- Definitional formula for `geomZ5`. -/
lemma geomZ5_def (s : ℕ) :
    geomZ5 s = ∑ v ∈ Finset.range s, LaurentPolynomial.T (5 * (v : ℤ)) := by rfl

/-- The signed geometric polynomial $g_v(z)$ satisfying $(1 - z^5) g_v(z) = 1 - z^{5v}$
(Section 4, proof of Theorem `thm:expansion`). -/
noncomputable def signedGeomZ5 (v : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ v then
    ∑ i ∈ Finset.range v.toNat, LaurentPolynomial.T (5 * (i : ℤ))
  else
    -∑ i ∈ Finset.range (-v).toNat, LaurentPolynomial.T (5 * (v + (i : ℤ)))

/-- Definitional formula for `signedGeomZ5`. -/
lemma signedGeomZ5_def (v : ℤ) :
    signedGeomZ5 v =
      if 0 ≤ v then
        ∑ i ∈ Finset.range v.toNat, LaurentPolynomial.T (5 * (i : ℤ))
      else
        -∑ i ∈ Finset.range (-v).toNat, LaurentPolynomial.T (5 * (v + (i : ℤ))) := by rfl

/-- The Euler product $E(x) = (x; x)_\infty \in \mathbb{Z}[[x]]$. -/
noncomputable def eulerE : SeriesZ := PowerSeries.pentagonalSeries ℤ

/-- Definitional formula for `eulerE`. -/
lemma eulerE_def : eulerE = PowerSeries.pentagonalSeries ℤ := by rfl

/-- The partition generating series $E(x)^{-1} = (x; x)_\infty^{-1} \in \mathbb{Z}[[x]]$. -/
noncomputable def eulerEInv : SeriesZ := Nat.Partition.partitionSeries ℤ

/-- Definitional formula for `eulerEInv`. -/
lemma eulerEInv_def : eulerEInv = Nat.Partition.partitionSeries ℤ := by rfl

/-- The dilated Euler product $D(q) = (q^2; q^2)_\infty \in \mathbb{Z}[[q]]$. -/
noncomputable def eulerD : SeriesZ := PowerSeries.expand 2 (NeZero.ne 2) eulerE

/-- Definitional formula for `eulerD`. -/
lemma eulerD_def : eulerD = PowerSeries.expand 2 (NeZero.ne 2) eulerE := by rfl

/-- The inverse dilated Euler product $D(q)^{-1} = (q^2; q^2)_\infty^{-1} \in \mathbb{Z}[[q]]$. -/
noncomputable def eulerDInv : SeriesZ := PowerSeries.expand 2 (NeZero.ne 2) eulerEInv

/-- Definitional formula for `eulerDInv`. -/
lemma eulerDInv_def : eulerDInv = PowerSeries.expand 2 (NeZero.ne 2) eulerEInv := by rfl

/-- $D(q)$ embedded in $\mathbb{Z}[u, u^{-1}][[q]]$. -/
noncomputable def eulerDUQ : SeriesUQ := liftZToUQ eulerD

/-- Definitional formula for `eulerDUQ`. -/
lemma eulerDUQ_def : eulerDUQ = liftZToUQ eulerD := by rfl

/-- $D(q)^{-1}$ embedded in $\mathbb{Z}[u, u^{-1}][[q]]$. -/
noncomputable def eulerDInvUQ : SeriesUQ := liftZToUQ eulerDInv

/-- Definitional formula for `eulerDInvUQ`. -/
lemma eulerDInvUQ_def : eulerDInvUQ = liftZToUQ eulerDInv := by rfl

/-- $D(q)$ embedded in $\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$. -/
noncomputable def eulerDUZQ : SeriesUZQ := liftZToUZQ eulerD

/-- Definitional formula for `eulerDUZQ`. -/
lemma eulerDUZQ_def : eulerDUZQ = liftZToUZQ eulerD := by rfl

/-- $D(q)^{-1}$ embedded in $\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$. -/
noncomputable def eulerDInvUZQ : SeriesUZQ := liftZToUZQ eulerDInv

/-- Definitional formula for `eulerDInvUZQ`. -/
lemma eulerDInvUZQ_def : eulerDInvUZQ = liftZToUZQ eulerDInv := by rfl

/-- The two-core theta series $S(u, q) = \sum_{j \in \mathbb{Z}} u^j q^{j(2j-1)} \in
\mathbb{Z}[u, u^{-1}][[q]]$. -/
noncomputable def thetaS : SeriesUQ :=
  PowerSeries.mk fun n ↦
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if j * (2 * j - 1) = (n : ℤ) then LaurentPolynomial.T j else 0

/-- Definitional formula for `thetaS`. -/
lemma thetaS_def :
    thetaS = PowerSeries.mk fun n ↦
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if j * (2 * j - 1) = (n : ℤ) then LaurentPolynomial.T j else 0 := by rfl

/-- The inverted two-core theta series $S(u^{-1}, q) \in \mathbb{Z}[u, u^{-1}][[q]]$. -/
noncomputable def thetaSInv : SeriesUQ := invertU thetaS

/-- Definitional formula for `thetaSInv`. -/
lemma thetaSInv_def : thetaSInv = invertU thetaS := by rfl

/-- The $d$-fold theta product $U_{d, k}(u, q) = u^{k/2 - 1} S(u, q)^{d - k} S(u^{-1}, q)^k$
for even $k \le d$ (Section 7, Lemma `lem:common-theta-index-transformations`). -/
noncomputable def thetaU (d k : ℕ) : SeriesUQ :=
  PowerSeries.C (LaurentPolynomial.T ((k : ℤ) / 2 - 1)) * thetaS ^ (d - k) * thetaSInv ^ k

/-- Definitional formula for `thetaU`. -/
lemma thetaU_def (d k : ℕ) :
    thetaU d k =
      PowerSeries.C (LaurentPolynomial.T ((k : ℤ) / 2 - 1)) *
        thetaS ^ (d - k) * thetaSInv ^ k := by rfl

/-- The five-factor theta product $\Theta^{(k)}(u, q) = u^{k/2 - 1} S(u, q)^{5 - k} S(u^{-1}, q)^k$
for $k \in \{0, 2, 4\}$ (Corollary `cor:mixed-five-theta`). -/
noncomputable def thetaK (k : ℕ) : SeriesUQ := thetaU 5 k

/-- Definitional formula for `thetaK`. -/
lemma thetaK_def (k : ℕ) : thetaK k = thetaU 5 k := by rfl

/-- The general two-theta kernel
$\mathcal{F}_{\ell, t}(u, q) = (u S(u^{-1}, q)^2 - q^{2t+1} S(u, q)^2) / D(q)^\ell$
(Section 3, Equation `eq:general-kernel`). -/
noncomputable def thetaKernel (ℓ t : ℕ) : SeriesUQ :=
  (PowerSeries.C (LaurentPolynomial.T 1) * thetaSInv ^ 2 -
    PowerSeries.X ^ (2 * t + 1) * thetaS ^ 2) * eulerDInvUQ ^ ℓ

/-- Definitional formula for `thetaKernel`. -/
lemma thetaKernel_def (ℓ t : ℕ) :
    thetaKernel ℓ t =
      (PowerSeries.C (LaurentPolynomial.T 1) * thetaSInv ^ 2 -
        PowerSeries.X ^ (2 * t + 1) * thetaS ^ 2) * eulerDInvUQ ^ ℓ := by rfl

/-- The one-factor lattice kernel $\mathsf{A} = (\Theta^{(0)} - q \Theta^{(2)}) / D(q)$
(Section 6). -/
noncomputable def kernelA : SeriesUQ :=
  (thetaK 0 - PowerSeries.X * thetaK 2) * eulerDInvUQ

/-- Definitional formula for `kernelA`. -/
lemma kernelA_def : kernelA = (thetaK 0 - PowerSeries.X * thetaK 2) * eulerDInvUQ := by rfl

/-- The one-factor lattice kernel $\mathsf{A}' = (\Theta^{(2)} - q \Theta^{(0)}) / D(q)$
(Section 6). -/
noncomputable def kernelA' : SeriesUQ :=
  (thetaK 2 - PowerSeries.X * thetaK 0) * eulerDInvUQ

/-- Definitional formula for `kernelA'`. -/
lemma kernelA'_def : kernelA' = (thetaK 2 - PowerSeries.X * thetaK 0) * eulerDInvUQ := by rfl

/-- The one-factor lattice kernel $\mathsf{B} = (\Theta^{(2)} - q \Theta^{(4)}) / D(q)$
(Section 6). -/
noncomputable def kernelB : SeriesUQ :=
  (thetaK 2 - PowerSeries.X * thetaK 4) * eulerDInvUQ

/-- Definitional formula for `kernelB`. -/
lemma kernelB_def : kernelB = (thetaK 2 - PowerSeries.X * thetaK 4) * eulerDInvUQ := by rfl

/-- The one-factor lattice kernel $\mathsf{C} = (\Theta^{(4)} - q \Theta^{(2)}) / D(q)$
(Section 6). -/
noncomputable def kernelC : SeriesUQ :=
  (thetaK 4 - PowerSeries.X * thetaK 2) * eulerDInvUQ

/-- Definitional formula for `kernelC`. -/
lemma kernelC_def : kernelC = (thetaK 4 - PowerSeries.X * thetaK 2) * eulerDInvUQ := by rfl

/-- The one-factor lattice kernel $\mathsf{E} = (1 - q^2) \Theta^{(2)} / D(q)$ (Section 6). -/
noncomputable def kernelE : SeriesUQ :=
  (1 - PowerSeries.X ^ 2) * thetaK 2 * eulerDInvUQ

/-- Definitional formula for `kernelE`. -/
lemma kernelE_def : kernelE = (1 - PowerSeries.X ^ 2) * thetaK 2 * eulerDInvUQ := by rfl

/-! ### Partition statistics: BG-rank, integer five-core crank, and generating series -/

/-- The Berkovich–Garvan rank (BG-rank) of a Young diagram:
$\mathrm{BG}(\mu) = \sum_{(i, j) \in \mu} (-1)^{i + j}$ (Equation `eq:bg-def`). -/
def bgRank (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, (-1 : ℤ) ^ (c.1 + c.2)

/-- Definitional formula for `bgRank`. -/
lemma bgRank_def (μ : YoungDiagram) :
    bgRank μ = ∑ c ∈ μ.cells, (-1 : ℤ) ^ (c.1 + c.2) := by rfl

@[simp]
lemma bgRank_bot : bgRank (⊥ : YoungDiagram) = 0 := by
  simp [bgRank]

/-- The BG-rank of an integer partition `p : Nat.Partition n`. -/
def partBgRank {n : ℕ} (p : n.Partition) : ℤ :=
  bgRank (YoungDiagram.ofPartition p)

/-- Definitional formula for `partBgRank`. -/
lemma partBgRank_def {n : ℕ} (p : n.Partition) :
    partBgRank p = bgRank (YoungDiagram.ofPartition p) := by rfl

/-- Number of cells $R_r(\mu)$ in a Young diagram whose content $j - i$ is congruent to
$r \pmod 5$ (Section 1). -/
def contentCount (r : Fin 5) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 = (r.1 : ℤ)).card

/-- Definitional formula for `contentCount`. -/
lemma contentCount_def (r : Fin 5) (μ : YoungDiagram) :
    contentCount r μ =
      (μ.cells.filter fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 = (r.1 : ℤ)).card := by rfl

@[simp]
lemma contentCount_bot (r : Fin 5) : contentCount r (⊥ : YoungDiagram) = 0 := by
  simp [contentCount]

/-- The integer five-core crank $\mathrm{cc}(\mu) = 1 + 2(R_0(\mu) - R_4(\mu)) + R_1(\mu) -
R_3(\mu)$ of a Young diagram (Equation `eq:crank-def`). -/
def fiveCoreCrank (μ : YoungDiagram) : ℤ :=
  1 + 2 * ((contentCount 0 μ : ℤ) - (contentCount 4 μ : ℤ)) +
    (contentCount 1 μ : ℤ) - (contentCount 3 μ : ℤ)

/-- Definitional formula for `fiveCoreCrank`. -/
lemma fiveCoreCrank_def (μ : YoungDiagram) :
    fiveCoreCrank μ =
      1 + 2 * ((contentCount 0 μ : ℤ) - (contentCount 4 μ : ℤ)) +
        (contentCount 1 μ : ℤ) - (contentCount 3 μ : ℤ) := by rfl

@[simp]
lemma fiveCoreCrank_bot : fiveCoreCrank (⊥ : YoungDiagram) = 1 := by
  simp [fiveCoreCrank]

/-- The integer five-core crank of an integer partition `p : Nat.Partition n`. -/
def partFiveCoreCrank {n : ℕ} (p : n.Partition) : ℤ :=
  fiveCoreCrank (YoungDiagram.ofPartition p)

/-- Definitional formula for `partFiveCoreCrank`. -/
lemma partFiveCoreCrank_def {n : ℕ} (p : n.Partition) :
    partFiveCoreCrank p = fiveCoreCrank (YoungDiagram.ofPartition p) := by rfl

/-- The crank Laurent polynomial
$K_{n, j}(z) = \sum_{\lambda \vdash 5n + 4, \, \mathrm{BG}(\lambda) = j} z^{\mathrm{cc}(\lambda)}$
(Equation `eq:K-def`). -/
noncomputable def crankPoly (n : ℕ) (j : ℤ) : LaurentPolynomial ℤ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦ partBgRank p = j),
    LaurentPolynomial.T (partFiveCoreCrank p)

/-- Definitional formula for `crankPoly`. -/
lemma crankPoly_def (n : ℕ) (j : ℤ) :
    crankPoly n j =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦ partBgRank p = j),
        LaurentPolynomial.T (partFiveCoreCrank p) := by rfl

/-- The joint generating series
$\Psi(u, z, q) = \sum_{n \ge 0} q^{n+1} \sum_{j \in \mathbb{Z}} u^j K_{n, j}(z) \in
\mathbb{Z}[u, u^{-1}, z, z^{-1}][[q]]$ (Equation `eq:intro-Psi`). -/
noncomputable def jointSeries : SeriesUZQ :=
  PowerSeries.mk fun m ↦
    match m with
    | 0 => 0
    | n + 1 =>
      ∑ p : Nat.Partition (5 * n + 4),
        LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p)) *
          LaurentPolynomial.T (partBgRank p)

/-- Definitional formula for `jointSeries`. -/
lemma jointSeries_def :
    jointSeries = PowerSeries.mk fun m ↦
      match m with
      | 0 => 0
      | n + 1 =>
        ∑ p : Nat.Partition (5 * n + 4),
          LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p)) *
            LaurentPolynomial.T (partBgRank p) := by rfl

/-- The ten-core numerator series $\Omega(u, z, q) = D(q)^{10} \Psi(u, z, q)$
(Equation `eq:G9-def`). -/
noncomputable def tenCoreSeries : SeriesUZQ :=
  eulerDUZQ ^ 10 * jointSeries

/-- Definitional formula for `tenCoreSeries`. -/
lemma tenCoreSeries_def : tenCoreSeries = eulerDUZQ ^ 10 * jointSeries := by rfl

/-! ### Affine core-coordinate lattice $\mathcal{A}$ -/

/-- The affine lattice $\mathcal{A} = \{a \in \mathbb{Z}^5 \mid \sum_{i=0}^4 a_i = 1\}$
(Equation `eq:A-QL`). -/
abbrev LatticeA : Type := {a : Fin 5 → ℤ // ∑ i : Fin 5, a i = 1}

/-- The quadratic form $Q(a) = \sum_{i=0}^4 (a_i^2 - a_i a_{i+1})$ with cyclic indices mod $5$
(Equation `eq:A-QL`). -/
def quadQ (a : Fin 5 → ℤ) : ℤ :=
  ∑ i : Fin 5, (a i ^ 2 - a i * a (i + 1))

/-- Definitional formula for `quadQ`. -/
lemma quadQ_def (a : Fin 5 → ℤ) :
    quadQ a = ∑ i : Fin 5, (a i ^ 2 - a i * a (i + 1)) := by rfl

/-- Explicit five-term expansion of `quadQ`. -/
lemma quadQ_eq_sum (a : Fin 5 → ℤ) :
    quadQ a =
      (a 0 ^ 2 - a 0 * a 1) + (a 1 ^ 2 - a 1 * a 2) + (a 2 ^ 2 - a 2 * a 3) +
        (a 3 ^ 2 - a 3 * a 4) + (a 4 ^ 2 - a 4 * a 0) := by
  simp [quadQ, Fin.sum_univ_five]; ring

/-- The linear form $L(a) = \sum_{i=0}^4 i a_i$ (Equation `eq:A-QL`). -/
def linL (a : Fin 5 → ℤ) : ℤ :=
  ∑ i : Fin 5, (i.1 : ℤ) * a i

/-- Definitional formula for `linL`. -/
lemma linL_def (a : Fin 5 → ℤ) :
    linL a = ∑ i : Fin 5, (i.1 : ℤ) * a i := by rfl

/-- Explicit expansion of `linL`. -/
lemma linL_eq_sum (a : Fin 5 → ℤ) :
    linL a = a 1 + 2 * a 2 + 3 * a 3 + 4 * a 4 := by
  simp [linL, Fin.sum_univ_five]

/-- The affine charge map $a \mapsto c(a)$ sending $\mathcal{A}$ to five-core runner charges of
size $4 \pmod 5$ (Equation `eq:charge-map`). -/
def chargeOfA (a : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![a 0 + a 4, -a 0 + a 1 + a 4, -a 1 + a 2, -a 2 + a 3 - a 4, -a 3 - a 4]

/-- Definitional formula for `chargeOfA`. -/
lemma chargeOfA_def (a : Fin 5 → ℤ) :
    chargeOfA a =
      ![a 0 + a 4, -a 0 + a 1 + a 4, -a 1 + a 2, -a 2 + a 3 - a 4, -a 3 - a 4] := by rfl

@[simp] lemma chargeOfA_zero (a : Fin 5 → ℤ) : chargeOfA a 0 = a 0 + a 4 := by rfl
@[simp] lemma chargeOfA_one (a : Fin 5 → ℤ) : chargeOfA a 1 = -a 0 + a 1 + a 4 := by rfl
@[simp] lemma chargeOfA_two (a : Fin 5 → ℤ) : chargeOfA a 2 = -a 1 + a 2 := by rfl
@[simp] lemma chargeOfA_three (a : Fin 5 → ℤ) : chargeOfA a 3 = -a 2 + a 3 - a 4 := by rfl
@[simp] lemma chargeOfA_four (a : Fin 5 → ℤ) : chargeOfA a 4 = -a 3 - a 4 := by rfl

/-- The inverse map $c \mapsto a(c)$ on five-core runner charges of size $4 \pmod 5$
(Equation `eq:inverse`). -/
def aOfCharge (c : Fin 5 → ℤ) : Fin 5 → ℤ :=
  let a4 := (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) / 5
  let a0 := c 0 - a4
  let a1 := c 0 + c 1 - 2 * a4
  let a2 := a1 + c 2
  let a3 := -c 4 - a4
  ![a0, a1, a2, a3, a4]

/-- Definitional formula for `aOfCharge`. -/
lemma aOfCharge_def (c : Fin 5 → ℤ) :
    aOfCharge c =
      let a4 := (4 * c 0 + 3 * c 1 + 2 * c 2 + c 3 - 1) / 5
      let a0 := c 0 - a4
      let a1 := c 0 + c 1 - 2 * a4
      let a2 := a1 + c 2
      let a3 := -c 4 - a4
      ![a0, a1, a2, a3, a4] := by rfl

/-- The cyclic rotation $\rho(a_0, a_1, a_2, a_3, a_4) = (a_4, a_0, a_1, a_2, a_3)$
(Equation `eq:rotation`). -/
def rotRho (a : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![a 4, a 0, a 1, a 2, a 3]

/-- Definitional formula for `rotRho`. -/
lemma rotRho_def (a : Fin 5 → ℤ) : rotRho a = ![a 4, a 0, a 1, a 2, a 3] := by rfl

@[simp] lemma rotRho_zero (a : Fin 5 → ℤ) : rotRho a 0 = a 4 := by rfl
@[simp] lemma rotRho_one (a : Fin 5 → ℤ) : rotRho a 1 = a 0 := by rfl
@[simp] lemma rotRho_two (a : Fin 5 → ℤ) : rotRho a 2 = a 1 := by rfl
@[simp] lemma rotRho_three (a : Fin 5 → ℤ) : rotRho a 3 = a 2 := by rfl
@[simp] lemma rotRho_four (a : Fin 5 → ℤ) : rotRho a 4 = a 3 := by rfl

/-- The lattice pairing involution $T(a_0, a_1, a_2, a_3, a_4) =
(a_0, a_1 + a_4, a_2 + a_4, a_3, -a_4)$ (Equation `eq:T`). -/
def invT (a : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![a 0, a 1 + a 4, a 2 + a 4, a 3, -a 4]

/-- Definitional formula for `invT`. -/
lemma invT_def (a : Fin 5 → ℤ) : invT a = ![a 0, a 1 + a 4, a 2 + a 4, a 3, -a 4] := by rfl

@[simp] lemma invT_zero (a : Fin 5 → ℤ) : invT a 0 = a 0 := by rfl
@[simp] lemma invT_one (a : Fin 5 → ℤ) : invT a 1 = a 1 + a 4 := by rfl
@[simp] lemma invT_two (a : Fin 5 → ℤ) : invT a 2 = a 2 + a 4 := by rfl
@[simp] lemma invT_three (a : Fin 5 → ℤ) : invT a 3 = a 3 := by rfl
@[simp] lemma invT_four (a : Fin 5 → ℤ) : invT a 4 = -a 4 := by rfl

/-- The coordinate reflection $\iota(a_0, a_1, a_2, a_3, a_4) = (a_4, a_3, a_2, a_1, a_0)$
(proof of Corollary `cor:reciprocity`). -/
def reflIota (a : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![a 4, a 3, a 2, a 1, a 0]

/-- Definitional formula for `reflIota`. -/
lemma reflIota_def (a : Fin 5 → ℤ) : reflIota a = ![a 4, a 3, a 2, a 1, a 0] := by rfl

@[simp] lemma reflIota_zero (a : Fin 5 → ℤ) : reflIota a 0 = a 4 := by rfl
@[simp] lemma reflIota_one (a : Fin 5 → ℤ) : reflIota a 1 = a 3 := by rfl
@[simp] lemma reflIota_two (a : Fin 5 → ℤ) : reflIota a 2 = a 2 := by rfl
@[simp] lemma reflIota_three (a : Fin 5 → ℤ) : reflIota a 3 = a 1 := by rfl
@[simp] lemma reflIota_four (a : Fin 5 → ℤ) : reflIota a 4 = a 0 := by rfl

/-- Edge sign $e_i(a) = (-1)^{a_i + a_{i+1}} \in \{1, -1\}$ (Equation `eq:edge-signs`). -/
def edgeSign (a : Fin 5 → ℤ) (i : Fin 5) : ℤ :=
  if (a i + a (i + 1)) % 2 = 0 then 1 else -1

/-- Definitional formula for `edgeSign`. -/
lemma edgeSign_def (a : Fin 5 → ℤ) (i : Fin 5) :
    edgeSign a i = if (a i + a (i + 1)) % 2 = 0 then 1 else -1 := by rfl

/-- Number $k(a)$ of negative edge signs among $e_0(a), \ldots, e_4(a)$ (Section 2.3). -/
def negSignCount (a : Fin 5 → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 ↦ edgeSign a i = -1).card

/-- Definitional formula for `negSignCount`. -/
lemma negSignCount_def (a : Fin 5 → ℤ) :
    negSignCount a = (Finset.univ.filter fun i : Fin 5 ↦ edgeSign a i = -1).card := by rfl

/-- The theta weight $\Theta_a(u, q) = \Theta^{(k(a))}(u, q)$ associated to $a \in \mathcal{A}$
(Equations `eq:Phi-numerator` and `eq:Theta-Omega`). -/
noncomputable def thetaOfA (a : Fin 5 → ℤ) : SeriesUQ :=
  thetaK (negSignCount a)

/-- Definitional formula for `thetaOfA`. -/
lemma thetaOfA_def (a : Fin 5 → ℤ) : thetaOfA a = thetaK (negSignCount a) := by rfl

/-- The exceptional set
$\mathcal{E} = \{b \in \mathcal{A} : b_4 = 1, \, \{k(b), k(Tb)\} = \{0, 2\}\}$ of Section 5.2. -/
def exceptionalSet : Set LatticeA :=
  {b : LatticeA | b.1 4 = 1 ∧
    ({negSignCount b.1, negSignCount (invT b.1)} : Set ℕ) = {0, 2}}

/-- Definitional characterization of `exceptionalSet`. -/
lemma exceptionalSet_def :
    exceptionalSet =
      {b : LatticeA | b.1 4 = 1 ∧
        ({negSignCount b.1, negSignCount (invT b.1)} : Set ℕ) = {0, 2}} := by rfl

@[simp]
lemma mem_exceptionalSet_iff {b : LatticeA} :
    b ∈ exceptionalSet ↔
      b.1 4 = 1 ∧ ({negSignCount b.1, negSignCount (invT b.1)} : Set ℕ) = {0, 2} := by
  exact Iff.rfl

/-! ### Basic algebraic identities for Euler products, `thetaS`, and `jointSeries` -/

lemma eulerE_mul_eulerEInv : eulerE * eulerEInv = 1 :=
  Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ

lemma eulerEInv_mul_eulerE : eulerEInv * eulerE = 1 :=
  Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ

lemma eulerD_mul_eulerDInv : eulerD * eulerDInv = 1 := by
  rw [eulerD_def, eulerDInv_def, ← map_mul, eulerE_mul_eulerEInv, map_one]

lemma eulerDInv_mul_eulerD : eulerDInv * eulerD = 1 := by
  rw [mul_comm, eulerD_mul_eulerDInv]

lemma eulerDUQ_mul_eulerDInvUQ : eulerDUQ * eulerDInvUQ = 1 := by
  rw [eulerDUQ_def, eulerDInvUQ_def, ← map_mul, eulerD_mul_eulerDInv, map_one]

lemma eulerDInvUQ_mul_eulerDUQ : eulerDInvUQ * eulerDUQ = 1 := by
  rw [mul_comm, eulerDUQ_mul_eulerDInvUQ]

lemma eulerDUZQ_mul_eulerDInvUZQ : eulerDUZQ * eulerDInvUZQ = 1 := by
  rw [eulerDUZQ_def, eulerDInvUZQ_def, ← map_mul, eulerD_mul_eulerDInv, map_one]

lemma eulerDInvUZQ_mul_eulerDUZQ : eulerDInvUZQ * eulerDUZQ = 1 := by
  rw [mul_comm, eulerDUZQ_mul_eulerDInvUZQ]

lemma isNonnegZ_eulerEInv : IsNonnegZ eulerEInv := by
  intro n
  rw [eulerEInv_def, Nat.Partition.coeff_partitionSeries]
  exact Nat.cast_nonneg _

lemma isNonnegZ_eulerDInv : IsNonnegZ eulerDInv := by
  intro n
  rw [eulerDInv_def]
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul]
    exact isNonnegZ_eulerEInv k
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h]

private lemma laurent_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial R) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma coeff_coeff_thetaS (n : ℕ) (j : ℤ) :
    ((thetaS.coeff n).coeff j) = if j * (2 * j - 1) = (n : ℤ) then 1 else 0 := by
  rw [thetaS_def, PowerSeries.coeff_mk]
  have hsum :
      ((∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if i * (2 * i - 1) = (n : ℤ) then (LaurentPolynomial.T i : LaurentPolynomial ℤ)
          else 0).coeff j) =
        ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if i * (2 * i - 1) = (n : ℤ) then
            (if i = j then (1 : ℤ) else 0)
          else 0 := by
    rw [laurent_coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i * (2 * i - 1) = (n : ℤ)
    · simp only [h1, ↓reduceIte]
      exact LaurentPolynomial.T_apply j i
    · simp only [h1, ↓reduceIte]
      rfl
  rw [hsum]
  by_cases hj : j * (2 * j - 1) = (n : ℤ)
  · have hmem : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rw [Finset.mem_Icc]
      constructor <;> nlinarith
    simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      simp [hij]
    · intro hnot; exact False.elim (hnot hmem)
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i * (2 * i - 1) = (n : ℤ)
    · have hij : i ≠ j := fun h ↦ hj (h ▸ h1)
      simp [h1, hij]
    · simp [h1]

lemma coeffU_thetaS (j : ℤ) :
    coeffU j thetaS = PowerSeries.X ^ (j * (2 * j - 1)).toNat := by
  ext n
  rw [coeff_coeffU, coeff_coeff_thetaS, PowerSeries.coeff_X_pow]
  have hnn : 0 ≤ j * (2 * j - 1) := by
    rcases le_or_gt j 0 with h | h <;> nlinarith
  have hiff : j * (2 * j - 1) = (n : ℤ) ↔ n = (j * (2 * j - 1)).toNat := by
    omega
  simp [hiff]

lemma coeffU_thetaSInv (j : ℤ) :
    coeffU j thetaSInv = PowerSeries.X ^ (j * (2 * j + 1)).toNat := by
  ext n
  rw [coeff_coeffU, thetaSInv_def, coeff_coeff_invertU, coeff_coeff_thetaS, PowerSeries.coeff_X_pow]
  have hnn : 0 ≤ j * (2 * j + 1) := by
    rcases le_or_gt 0 j with h | h <;> nlinarith
  have hEq : (-j) * (2 * (-j) - 1) = j * (2 * j + 1) := by ring
  rw [hEq]
  have hiff : j * (2 * j + 1) = (n : ℤ) ↔ n = (j * (2 * j + 1)).toNat := by
    omega
  simp [hiff]

lemma isNonnegUQ_thetaS : IsNonnegUQ thetaS := by
  intro n j
  rw [coeff_coeff_thetaS]
  split_ifs <;> norm_num

lemma isNonnegUQ_thetaSInv : IsNonnegUQ thetaSInv := by
  intro n j
  rw [thetaSInv_def, coeff_coeff_invertU]
  exact isNonnegUQ_thetaS n (-j)

@[simp]
lemma coeff_jointSeries_zero : jointSeries.coeff 0 = 0 := by
  simp [jointSeries]

lemma coeffQU_jointSeries_succ (n : ℕ) (j : ℤ) :
    coeffQU (n + 1) j jointSeries = crankPoly n j := by
  rw [coeffQU_def, jointSeries_def, PowerSeries.coeff_mk, crankPoly_def]
  rw [laurent_coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  split_ifs <;> simp

lemma coeffQU_jointSeries_zero (j : ℤ) :
    coeffQU 0 j jointSeries = 0 := by
  simp [coeffQU, jointSeries]

lemma sum_rotRho (a : Fin 5 → ℤ) : ∑ i : Fin 5, rotRho a i = ∑ i : Fin 5, a i := by
  simp [Fin.sum_univ_five]; ring

lemma sum_invT (a : Fin 5 → ℤ) : ∑ i : Fin 5, invT a i = ∑ i : Fin 5, a i := by
  simp [Fin.sum_univ_five]; ring

lemma sum_reflIota (a : Fin 5 → ℤ) : ∑ i : Fin 5, reflIota a i = ∑ i : Fin 5, a i := by
  simp [Fin.sum_univ_five]; ring

lemma invT_invT (a : Fin 5 → ℤ) : invT (invT a) = a := by
  ext i; fin_cases i <;> simp [invT]

lemma reflIota_reflIota (a : Fin 5 → ℤ) : reflIota (reflIota a) = a := by
  ext i; fin_cases i <;> simp [reflIota]

lemma fiveCyclotomic_mul_one_sub_T :
    (1 - LaurentPolynomial.T 1) * fiveCyclotomic = 1 - LaurentPolynomial.T 5 := by
  rw [fiveCyclotomic_def]
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; rfl
  have h2 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 2 =
      LaurentPolynomial.T 3 := by rw [← LaurentPolynomial.T_add]; rfl
  have h3 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 3 =
      LaurentPolynomial.T 4 := by rw [← LaurentPolynomial.T_add]; rfl
  have h4 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 4 =
      LaurentPolynomial.T 5 := by rw [← LaurentPolynomial.T_add]; rfl
  calc ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 1) *
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 +
          LaurentPolynomial.T 3 + LaurentPolynomial.T 4)
      = (1 : LaurentPolynomial ℤ) + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 +
          LaurentPolynomial.T 3 + LaurentPolynomial.T 4 -
          (LaurentPolynomial.T 1 + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 +
            LaurentPolynomial.T 1 * LaurentPolynomial.T 2 +
            LaurentPolynomial.T 1 * LaurentPolynomial.T 3 +
            LaurentPolynomial.T 1 * LaurentPolynomial.T 4) := by ring
    _ = (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 5 := by rw [h1, h2, h3, h4]; ring

lemma fiveCyclotomic_ne_zero : fiveCyclotomic ≠ 0 := by
  intro h
  have h0 : fiveCyclotomic.coeff 0 = 0 := by rw [h]; simp
  rw [fiveCyclotomic_def] at h0
  simp [LaurentPolynomial.T_apply] at h0

end Papers.arxiv_2610_28186
