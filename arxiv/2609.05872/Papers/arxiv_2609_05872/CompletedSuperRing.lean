module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.Supercommutative
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Papers.arxiv_2609_05872.GhostAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completed Supercommutative Formal Series Ring for Faddeev--Popov--BRST Perturbation Theory

Formalizes the completed formal series ring $R$ and its supercommutative $A$-algebra structure
from Section 3 (Definition 3.2 and Proposition 3.3) of Jiuhe Liu, "An Algebraic Proof of
Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* the completed formal series carrier `FormalBRSTSeries A n m` ($R$), Cauchy convolution product,
  and $A$-algebra structure;
* generators `ofCoeff`, `ofGhost`, `varH`, `varHInv`, `varX`, `varC`, `varCBar`;
* Proposition 3.3: the $\mathbb{Z}_2$-graded supercommutative $A$-algebra structure
  `paritySubmodule`, `GradedAlgebra`, and `Superalgebra.IsSuperCommutative`.

The projective truncation modules $G^k$, inverse limit equivalence $R \simeq_A \varprojlim_k G^k$,
degree filtration $F_l$, and locally finite exponential $\exp : F_1 \to R$ are formalized in
`Papers.arxiv_2609_05872.FiltrationAndExp`.

## Main declarations

* `FormalBRSTSeries`: completed formal series ring $R$.
* `FormalBRSTSeries.monomial`, `FormalBRSTSeries.ofCoeff`, `FormalBRSTSeries.ofGhost`,
  `FormalBRSTSeries.varH`, `FormalBRSTSeries.varHInv`, `FormalBRSTSeries.varX`,
  `FormalBRSTSeries.varC`, `FormalBRSTSeries.varCBar`: monomials and coordinate/ghost generators.
* `FormalBRSTSeries.paritySubmodule`, `FormalBRSTSeries.instGradedAlgebraParitySubmodule`,
  `FormalBRSTSeries.instIsSuperCommutativeParitySubmodule`: Proposition 3.3 supercommutative
  graded $A$-algebra structure on $R$.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Definition 3.2 (lines 201--213) and Proposition 3.3 (lines 219--221) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators

/-- The completed formal series ring $R = \varprojlim_k G^k$, whose elements are
formal series $\sum_{\alpha \in \mathbb{Z},\, \beta \in \mathbb{N}^{n+m}}
u_{\alpha,\beta} h^\alpha X^\beta$ with $u_{\alpha,\beta} \in \bigwedge^* A\{c, \bar{c}\}$
having only finitely many nonzero terms of total degree $2\alpha + |\beta| \le k$ for each
$k \in \mathbb{Z}$. -/
@[ext]
structure FormalBRSTSeries (A : Type*) [CommRing A] (n m : ℕ) where
  /-- Coefficient in `GhostAlgebra A m` of the monomial $h^\alpha X^\beta$. -/
  coeff : BosonIndex n m → GhostAlgebra A m
  /-- Finiteness of terms of degree $\le k$ for every $k \in \mathbb{Z}$. -/
  finite_deg : ∀ k : ℤ, { idx : BosonIndex n m | coeff idx ≠ 0 ∧ bosonDeg idx ≤ k }.Finite

section FormalBRSTSeries

variable {A : Type*} [CommRing A] {n m : ℕ}

namespace FormalBRSTSeries

/-- Degree lower bound for an element of `FormalBRSTSeries A n m` (returning `0` when zero). -/
noncomputable def minDeg (f : FormalBRSTSeries A n m) : ℤ := by
  classical
  exact if h : ∃ idx, f.coeff idx ≠ 0 then
    let idx₀ := h.choose
    let S := (f.finite_deg (bosonDeg idx₀)).toFinset
    have hS : S.Nonempty := ⟨idx₀, (f.finite_deg _).mem_toFinset.mpr ⟨h.choose_spec, le_rfl⟩⟩
    (S.image bosonDeg).min' (hS.image bosonDeg)
  else 0

theorem minDeg_le {f : FormalBRSTSeries A n m} {idx : BosonIndex n m} (hidx : f.coeff idx ≠ 0) :
    minDeg f ≤ bosonDeg idx := by
  classical
  have hex : ∃ idx, f.coeff idx ≠ 0 := ⟨idx, hidx⟩
  unfold minDeg
  simp only [hex, ↓reduceDIte]
  set idx₀ := hex.choose
  set S := (f.finite_deg (bosonDeg idx₀)).toFinset
  have hS : S.Nonempty := ⟨idx₀, (f.finite_deg _).mem_toFinset.mpr ⟨hex.choose_spec, le_rfl⟩⟩
  change (S.image bosonDeg).min' (hS.image bosonDeg) ≤ bosonDeg idx
  by_cases hle : bosonDeg idx ≤ bosonDeg idx₀
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨idx, (f.finite_deg _).mem_toFinset.mpr ⟨hidx, hle⟩, rfl⟩
  · push Not at hle
    have h0 : (S.image bosonDeg).min' (hS.image bosonDeg) ≤ bosonDeg idx₀ :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨idx₀, (f.finite_deg _).mem_toFinset.mpr
        ⟨hex.choose_spec, le_rfl⟩, rfl⟩)
    omega

theorem minDeg_ge_of_forall {f : FormalBRSTSeries A n m} {l : ℤ} (hl : l ≤ 0)
    (h : ∀ idx, f.coeff idx ≠ 0 → l ≤ bosonDeg idx) : l ≤ minDeg f := by
  classical
  unfold minDeg
  split_ifs with hex
  · set idx₀ := hex.choose
    set S := (f.finite_deg (bosonDeg idx₀)).toFinset
    have hS : S.Nonempty := ⟨idx₀, (f.finite_deg _).mem_toFinset.mpr ⟨hex.choose_spec, le_rfl⟩⟩
    obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S.image bosonDeg) (hS.image bosonDeg))
    rw [← hdeq]
    have hd_mem := (f.finite_deg _).mem_toFinset.mp hd
    exact h d hd_mem.1
  · exact hl

/-- Zero formal series. -/
instance : Zero (FormalBRSTSeries A n m) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

@[simp]
theorem zero_coeff (idx : BosonIndex n m) : (0 : FormalBRSTSeries A n m).coeff idx = 0 := by rfl

/-- Pointwise addition of formal series. -/
instance : Add (FormalBRSTSeries A n m) where
  add f g := ⟨fun idx ↦ f.coeff idx + g.coeff idx, fun k ↦ by
    refine ((f.finite_deg k).union (g.finite_deg k)).subset fun idx hidx ↦ ?_
    rcases hidx with ⟨hne, hd⟩
    by_cases hf : f.coeff idx = 0
    · right; exact ⟨fun hg ↦ hne (by simp [hf, hg]), hd⟩
    · left; exact ⟨hf, hd⟩⟩

@[simp]
theorem add_coeff (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (f + g).coeff idx = f.coeff idx + g.coeff idx := by rfl

/-- Pointwise negation of formal series. -/
instance : Neg (FormalBRSTSeries A n m) where
  neg f := ⟨fun idx ↦ -f.coeff idx, fun k ↦ by simpa using f.finite_deg k⟩

@[simp]
theorem neg_coeff (f : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (-f).coeff idx = -f.coeff idx := by rfl

/-- Pointwise subtraction of formal series. -/
instance : Sub (FormalBRSTSeries A n m) where
  sub f g := ⟨fun idx ↦ f.coeff idx - g.coeff idx, fun k ↦ by
    refine ((f.finite_deg k).union (g.finite_deg k)).subset fun idx hidx ↦ ?_
    rcases hidx with ⟨hne, hd⟩
    by_cases hf : f.coeff idx = 0
    · right; exact ⟨fun hg ↦ hne (by simp [hf, hg]), hd⟩
    · left; exact ⟨hf, hd⟩⟩

@[simp]
theorem sub_coeff (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (f - g).coeff idx = f.coeff idx - g.coeff idx := by rfl

/-- Coefficientwise scalar action on `FormalBRSTSeries A n m`. -/
instance {R : Type*} [CommSemiring R] [Algebra R A] : SMul R (FormalBRSTSeries A n m) where
  smul r f := ⟨fun idx ↦ r • f.coeff idx, fun k ↦ by
    refine (f.finite_deg k).subset fun idx hidx ↦ ?_
    exact ⟨fun hf ↦ hidx.1 (by simp [hf]), hidx.2⟩⟩

@[simp]
theorem smul_coeff {R : Type*} [CommSemiring R] [Algebra R A]
    (r : R) (f : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (r • f).coeff idx = r • f.coeff idx := by rfl

/-- Additive abelian group structure on `FormalBRSTSeries A n m`. -/
instance : AddCommGroup (FormalBRSTSeries A n m) where
  add_assoc a b c := by ext idx; simp [add_assoc]
  zero_add a := by ext idx; simp
  add_zero a := by ext idx; simp
  neg_add_cancel a := by ext idx; simp
  add_comm a b := by ext idx; simp [add_comm]
  sub_eq_add_neg a b := by ext idx; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → FormalBRSTSeries A n m)
    (idx : BosonIndex n m) :
    (∑ i ∈ s, f i).coeff idx = ∑ i ∈ s, (f i).coeff idx := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Module structure on `FormalBRSTSeries A n m` over any scalar ring `R` of `A`. -/
instance {R : Type*} [CommSemiring R] [Algebra R A] : Module R (FormalBRSTSeries A n m) where
  one_smul a := by ext idx; simp only [smul_coeff, one_smul]
  mul_smul r s a := by ext idx; simp only [smul_coeff, mul_smul]
  smul_zero r := by ext idx; simp only [smul_coeff, zero_coeff, smul_zero]
  smul_add r a b := by ext idx; simp only [smul_coeff, add_coeff, smul_add]
  add_smul r s a := by ext idx; simp only [smul_coeff, add_coeff, add_smul]
  zero_smul a := by ext idx; simp only [smul_coeff, zero_coeff, zero_smul]

/-- Monomial $u \cdot h^\alpha X^\beta$ in `FormalBRSTSeries A n m`. -/
noncomputable def monomial (idx : BosonIndex n m) (u : GhostAlgebra A m) :
    FormalBRSTSeries A n m where
  coeff i := if i = idx then u else 0
  finite_deg _ := by
    refine (Set.finite_singleton idx).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hne
    simp [hne] at hi

theorem monomial_coeff (idx i : BosonIndex n m) (u : GhostAlgebra A m) :
    (monomial idx u : FormalBRSTSeries A n m).coeff i = if i = idx then u else 0 := by rfl

@[simp]
theorem monomial_coeff_self (idx : BosonIndex n m) (u : GhostAlgebra A m) :
    (monomial idx u : FormalBRSTSeries A n m).coeff idx = u := by
  simp [monomial]

theorem monomial_coeff_of_ne {idx i : BosonIndex n m} (h : i ≠ idx) (u : GhostAlgebra A m) :
    (monomial idx u : FormalBRSTSeries A n m).coeff i = 0 := by
  simp [monomial, h]

@[simp]
theorem monomial_zero (idx : BosonIndex n m) :
    (monomial idx 0 : FormalBRSTSeries A n m) = 0 := by
  ext i; simp [monomial_coeff]

theorem monomial_add (idx : BosonIndex n m) (u v : GhostAlgebra A m) :
    (monomial idx (u + v) : FormalBRSTSeries A n m) = monomial idx u + monomial idx v := by
  ext i; by_cases h : i = idx <;> simp [monomial_coeff, h]

theorem monomial_smul {R : Type*} [CommSemiring R] [Algebra R A]
    (idx : BosonIndex n m) (r : R) (u : GhostAlgebra A m) :
    (monomial idx (r • u) : FormalBRSTSeries A n m) = r • monomial idx u := by
  ext i; by_cases h : i = idx <;> simp [monomial_coeff, h]

theorem min_bosonDeg_le_minDeg_monomial (idx : BosonIndex n m) (u : GhostAlgebra A m) :
    min (bosonDeg idx) 0 ≤ minDeg (monomial idx u) := by
  apply minDeg_ge_of_forall (min_le_right _ 0)
  intro i hi
  by_cases h : i = idx
  · subst h; exact min_le_left _ 0
  · simp [monomial, h] at hi

/-- Multiplicative identity $1 = h^0 X^0 \cdot 1$ in `FormalBRSTSeries A n m`. -/
noncomputable instance : One (FormalBRSTSeries A n m) where
  one := monomial (0, 0) 1

theorem one_def : (1 : FormalBRSTSeries A n m) = monomial (0, 0) 1 := by rfl

@[simp]
theorem one_coeff (idx : BosonIndex n m) :
    (1 : FormalBRSTSeries A n m).coeff idx = if idx = (0, 0) then 1 else 0 := by
  rw [one_def]
  simp [monomial]

theorem zero_le_minDeg_one : (0 : ℤ) ≤ minDeg (1 : FormalBRSTSeries A n m) := by
  rw [one_def]
  simpa using min_bosonDeg_le_minDeg_monomial (A := A) (n := n) (m := m) (0, 0) 1

/-- Cauchy convolution coefficient of $f \cdot g$ at monomial index `idx`. -/
noncomputable def mulCoeff (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    GhostAlgebra A m :=
  let Sf := (f.finite_deg (bosonDeg idx - minDeg g)).toFinset
  let Sg := (g.finite_deg (bosonDeg idx - minDeg f)).toFinset
  ∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = idx, f.coeff p.1 * g.coeff p.2

private theorem mulCoeff_eq_sum_of_bounds (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m)
    {df dg : ℤ} (hdf : bosonDeg idx - minDeg g ≤ df) (hdg : bosonDeg idx - minDeg f ≤ dg) :
    mulCoeff f g idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * g.coeff p.2 := by
  unfold mulCoeff
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hdf⟩, ⟨hp.1.2.1, hp.1.2.2.trans hdg⟩⟩, hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp hnot
    by_cases hf0 : f.coeff p.1 = 0
    · simp [hf0]
    · by_cases hg0 : g.coeff p.2 = 0
      · simp [hg0]
      · exfalso
        apply hnot
        have h1 : minDeg f ≤ bosonDeg p.1 := minDeg_le hf0
        have h2 : minDeg g ≤ bosonDeg p.2 := minDeg_le hg0
        have hsum : bosonDeg p.1 + bosonDeg p.2 = bosonDeg idx := by
          rw [← bosonDeg_add, hp.2]
        exact ⟨⟨⟨hf0, by omega⟩, ⟨hg0, by omega⟩⟩, hp.2⟩

/-- Cauchy convolution product on `FormalBRSTSeries A n m`. -/
noncomputable instance : Mul (FormalBRSTSeries A n m) where
  mul f g :=
    { coeff := mulCoeff f g
      finite_deg := fun k ↦ by
        let Sf := (f.finite_deg (k - minDeg g)).toFinset
        let Sg := (g.finite_deg (k - minDeg f)).toFinset
        refine ((Sf ×ˢ Sg).image fun p ↦ p.1 + p.2).finite_toSet.subset fun idx hidx ↦ ?_
        rcases hidx with ⟨hne, hk⟩
        rw [mulCoeff_eq_sum_of_bounds f g idx (df := k - minDeg g) (dg := k - minDeg f)
          (by omega) (by omega)] at hne
        obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
          Finset.mem_coe]
        exact ⟨p, hp.1, hp.2⟩ }

theorem mul_coeff (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (f * g).coeff idx =
      ∑ p ∈ (f.finite_deg (bosonDeg idx - minDeg g)).toFinset ×ˢ
        (g.finite_deg (bosonDeg idx - minDeg f)).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * g.coeff p.2 := by
  change mulCoeff f g idx = _
  unfold mulCoeff
  rfl

/-- Cauchy convolution formula evaluated on any degree upper bounds `df`, `dg`. -/
theorem mul_coeff_eq_sum_of_bounds (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m)
    {df dg : ℤ} (hdf : bosonDeg idx - minDeg g ≤ df) (hdg : bosonDeg idx - minDeg f ≤ dg) :
    (f * g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * g.coeff p.2 :=
  mulCoeff_eq_sum_of_bounds f g idx hdf hdg

private theorem min_minDeg_add_le_minDeg_mul (f g : FormalBRSTSeries A n m) :
    min (minDeg f) 0 + min (minDeg g) 0 ≤ minDeg (f * g) := by
  apply minDeg_ge_of_forall (by omega)
  intro idx hne
  rw [mul_coeff] at hne
  obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq] at hp
  have h1 := minDeg_le hp.1.1.1
  have h2 := minDeg_le hp.1.2.1
  rw [← hp.2, bosonDeg_add]
  omega

/-- Associative ring structure on `FormalBRSTSeries A n m`. -/
noncomputable instance : Ring (FormalBRSTSeries A n m) where
  add := (· + ·)
  add_assoc := add_assoc
  zero := 0
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := sub_eq_add_neg
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  zsmul := zsmulRec
  one := 1
  mul := (· * ·)
  left_distrib f g h := by
    ext idx
    let df := max (bosonDeg idx - minDeg (g + h))
      (max (bosonDeg idx - minDeg g) (bosonDeg idx - minDeg h))
    let dg := bosonDeg idx - minDeg f
    have h1 : (f * (g + h)).coeff idx =
        ∑ p ∈ (f.finite_deg df).toFinset ×ˢ ((g + h).finite_deg dg).toFinset with p.1 + p.2 = idx,
          f.coeff p.1 * (g + h).coeff p.2 :=
      mul_coeff_eq_sum_of_bounds f (g + h) idx (le_max_left _ _) le_rfl
    have h2 : (f * g).coeff idx =
        ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
          f.coeff p.1 * g.coeff p.2 :=
      mul_coeff_eq_sum_of_bounds f g idx (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
    have h3 : (f * h).coeff idx =
        ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (h.finite_deg dg).toFinset with p.1 + p.2 = idx,
          f.coeff p.1 * h.coeff p.2 :=
      mul_coeff_eq_sum_of_bounds f h idx (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl
    let Sg := (g.finite_deg dg).toFinset ∪ (h.finite_deg dg).toFinset
    have extend_sum : ∀ (S : Finset (BosonIndex n m)) (k : FormalBRSTSeries A n m),
        S ⊆ Sg → (∀ x, k.coeff x ≠ 0 → bosonDeg x ≤ dg → x ∈ S) →
        (∑ p ∈ (f.finite_deg df).toFinset ×ˢ S with p.1 + p.2 = idx, f.coeff p.1 * k.coeff p.2) =
        ∑ p ∈ (f.finite_deg df).toFinset ×ˢ Sg with p.1 + p.2 = idx, f.coeff p.1 * k.coeff p.2 := by
      intro S k hS hsub
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.1, hS hp.1.2⟩, hp.2⟩
      · simp only [Finset.mem_filter, Finset.mem_product] at hp hnot
        have hk0 : k.coeff p.2 = 0 := by
          by_contra hkne
          apply hnot
          refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
          have hd2 : bosonDeg p.2 ≤ dg := by
            simp only [Sg, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
            rcases hp.1.2 with hmem | hmem
            · exact hmem.2
            · exact hmem.2
          exact hsub p.2 hkne hd2
        simp [hk0]
    rw [add_coeff, h1, h2, h3]
    rw [extend_sum ((g + h).finite_deg dg).toFinset (g + h) (fun x hx ↦ by
      simp only [Sg, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        add_coeff] at hx ⊢
      by_cases hg0 : g.coeff x = 0
      · right; exact ⟨fun hh0 ↦ hx.1 (by simp [hg0, hh0]), hx.2⟩
      · left; exact ⟨hg0, hx.2⟩)
      (fun x hkne hd2 ↦ ((g + h).finite_deg dg).mem_toFinset.mpr ⟨hkne, hd2⟩)]
    rw [extend_sum (g.finite_deg dg).toFinset g Finset.subset_union_left
      (fun x hkne hd2 ↦ (g.finite_deg dg).mem_toFinset.mpr ⟨hkne, hd2⟩)]
    rw [extend_sum (h.finite_deg dg).toFinset h Finset.subset_union_right
      (fun x hkne hd2 ↦ (h.finite_deg dg).mem_toFinset.mpr ⟨hkne, hd2⟩)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [mul_add]
  right_distrib f g h := by
    ext idx
    let df := bosonDeg idx - minDeg h
    let dg := max (bosonDeg idx - minDeg (f + g))
      (max (bosonDeg idx - minDeg f) (bosonDeg idx - minDeg g))
    have h1 : ((f + g) * h).coeff idx =
        ∑ p ∈ ((f + g).finite_deg df).toFinset ×ˢ (h.finite_deg dg).toFinset with p.1 + p.2 = idx,
          (f + g).coeff p.1 * h.coeff p.2 :=
      mul_coeff_eq_sum_of_bounds (f + g) h idx le_rfl (le_max_left _ _)
    have h2 : (f * h).coeff idx =
        ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (h.finite_deg dg).toFinset with p.1 + p.2 = idx,
          f.coeff p.1 * h.coeff p.2 :=
      mul_coeff_eq_sum_of_bounds f h idx le_rfl (le_trans (le_max_left _ _) (le_max_right _ _))
    have h3 : (g * h).coeff idx =
        ∑ p ∈ (g.finite_deg df).toFinset ×ˢ (h.finite_deg dg).toFinset with p.1 + p.2 = idx,
          g.coeff p.1 * h.coeff p.2 :=
      mul_coeff_eq_sum_of_bounds g h idx le_rfl (le_trans (le_max_right _ _) (le_max_right _ _))
    let Sf := (f.finite_deg df).toFinset ∪ (g.finite_deg df).toFinset
    have extend_sum : ∀ (S : Finset (BosonIndex n m)) (k : FormalBRSTSeries A n m),
        S ⊆ Sf → (∀ x, k.coeff x ≠ 0 → bosonDeg x ≤ df → x ∈ S) →
        (∑ p ∈ S ×ˢ (h.finite_deg dg).toFinset with p.1 + p.2 = idx, k.coeff p.1 * h.coeff p.2) =
        ∑ p ∈ Sf ×ˢ (h.finite_deg dg).toFinset with p.1 + p.2 = idx, k.coeff p.1 * h.coeff p.2 := by
      intro S k hS hsub
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hS hp.1.1, hp.1.2⟩, hp.2⟩
      · simp only [Finset.mem_filter, Finset.mem_product] at hp hnot
        have hk0 : k.coeff p.1 = 0 := by
          by_contra hkne
          apply hnot
          refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
          have hd1 : bosonDeg p.1 ≤ df := by
            simp only [Sf, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
            rcases hp.1.1 with hmem | hmem
            · exact hmem.2
            · exact hmem.2
          exact hsub p.1 hkne hd1
        simp [hk0]
    rw [add_coeff, h1, h2, h3]
    rw [extend_sum ((f + g).finite_deg df).toFinset (f + g) (fun x hx ↦ by
      simp only [Sf, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        add_coeff] at hx ⊢
      by_cases hf0 : f.coeff x = 0
      · right; exact ⟨fun hg0 ↦ hx.1 (by simp [hf0, hg0]), hx.2⟩
      · left; exact ⟨hf0, hx.2⟩)
      (fun x hkne hd1 ↦ ((f + g).finite_deg df).mem_toFinset.mpr ⟨hkne, hd1⟩)]
    rw [extend_sum (f.finite_deg df).toFinset f Finset.subset_union_left
      (fun x hkne hd1 ↦ (f.finite_deg df).mem_toFinset.mpr ⟨hkne, hd1⟩)]
    rw [extend_sum (g.finite_deg df).toFinset g Finset.subset_union_right
      (fun x hkne hd1 ↦ (g.finite_deg df).mem_toFinset.mpr ⟨hkne, hd1⟩)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [add_mul]
  zero_mul f := by ext idx; simp [mul_coeff]
  mul_zero f := by ext idx; simp [mul_coeff]
  mul_assoc f g h := by
    ext idx
    let df := bosonDeg idx - min (minDeg g) 0 - min (minDeg h) 0
    let dg := bosonDeg idx - min (minDeg f) 0 - min (minDeg h) 0
    let dh := bosonDeg idx - min (minDeg f) 0 - min (minDeg g) 0
    let Sf := (f.finite_deg df).toFinset
    let Sg := (g.finite_deg dg).toFinset
    let Sh := (h.finite_deg dh).toFinset
    have hfg : ∀ i ∈ Sh, ∀ (hle : i.2 ≤ idx.2),
        (f * g).coeff (idx.1 - i.1, idx.2 - i.2) =
        ∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = (idx.1 - i.1, idx.2 - i.2),
          f.coeff p.1 * g.coeff p.2 := by
      intro i hi hle
      simp only [Sh, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
      have hmi : minDeg h ≤ bosonDeg i := minDeg_le hi.1
      have hdi : bosonDeg (idx.1 - i.1, idx.2 - i.2) = bosonDeg idx - bosonDeg i := by
        have hadd : (idx.1 - i.1, idx.2 - i.2) + i = idx := by
          ext <;> simp [sub_add_cancel, tsub_add_cancel_of_le hle]
        have := congrArg bosonDeg hadd
        rw [bosonDeg_add] at this
        omega
      exact mul_coeff_eq_sum_of_bounds f g _ (by omega) (by omega)
    have hgh : ∀ i ∈ Sf, ∀ (hle : i.2 ≤ idx.2),
        (g * h).coeff (idx.1 - i.1, idx.2 - i.2) =
        ∑ p ∈ Sg ×ˢ Sh with p.1 + p.2 = (idx.1 - i.1, idx.2 - i.2),
          g.coeff p.1 * h.coeff p.2 := by
      intro i hi hle
      simp only [Sf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
      have hmi : minDeg f ≤ bosonDeg i := minDeg_le hi.1
      have hdi : bosonDeg (idx.1 - i.1, idx.2 - i.2) = bosonDeg idx - bosonDeg i := by
        have hadd : i + (idx.1 - i.1, idx.2 - i.2) = idx := by
          ext <;> simp [add_sub_cancel, add_tsub_cancel_of_le hle]
        have := congrArg bosonDeg hadd
        rw [bosonDeg_add] at this
        omega
      exact mul_coeff_eq_sum_of_bounds g h _ (by omega) (by omega)
    have hmin_fg : min (minDeg f) 0 + min (minDeg g) 0 ≤ minDeg (f * g) :=
      min_minDeg_add_le_minDeg_mul f g
    have hmin_gh : min (minDeg g) 0 + min (minDeg h) 0 ≤ minDeg (g * h) :=
      min_minDeg_add_le_minDeg_mul g h
    have lhs_eq : ((f * g) * h).coeff idx =
        ∑ t ∈ (Sf ×ˢ Sg) ×ˢ Sh with t.1.1 + t.1.2 + t.2 = idx,
          (f.coeff t.1.1 * g.coeff t.1.2) * h.coeff t.2 := by
      rw [mul_coeff_eq_sum_of_bounds (f * g) h idx (df := bosonDeg idx - min (minDeg h) 0)
        (dg := dh) (by omega) (by omega)]
      calc ∑ p ∈ ((f * g).finite_deg (bosonDeg idx - min (minDeg h) 0)).toFinset ×ˢ Sh
              with p.1 + p.2 = idx, (f * g).coeff p.1 * h.coeff p.2
          = ∑ i ∈ Sh, ∑ p ∈ ((f * g).finite_deg (bosonDeg idx - min (minDeg h) 0)).toFinset,
              if p + i = idx then (f * g).coeff p * h.coeff i else 0 := by
            rw [Finset.sum_filter, Finset.sum_product_right]
        _ = ∑ i ∈ Sh, (if hle : i.2 ≤ idx.2 then
              (f * g).coeff (idx.1 - i.1, idx.2 - i.2) * h.coeff i else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            split_ifs with hle
            · rw [Finset.sum_eq_single (idx.1 - i.1, idx.2 - i.2)]
              · have hadd : (idx.1 - i.1, idx.2 - i.2) + i = idx := by
                  ext <;> simp [sub_add_cancel, tsub_add_cancel_of_le hle]
                simp [hadd]
              · intro j _ hj
                have hne : j + i ≠ idx := by
                  intro hsum; apply hj; ext <;> simp [← hsum]
                simp [hne]
              · intro hnot
                by_cases h0 : (f * g).coeff (idx.1 - i.1, idx.2 - i.2) = 0
                · simp [h0]
                · exfalso; apply hnot
                  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
                  refine ⟨h0, ?_⟩
                  simp only [Sh, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
                  have hmi : minDeg h ≤ bosonDeg i := minDeg_le hi.1
                  have hadd : (idx.1 - i.1, idx.2 - i.2) + i = idx := by
                    ext <;> simp [sub_add_cancel, tsub_add_cancel_of_le hle]
                  have := congrArg bosonDeg hadd
                  rw [bosonDeg_add] at this
                  omega
            · refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : j + i ≠ idx := fun hsum ↦ hle (by rw [← hsum]; simp)
              simp [hne]
        _ = ∑ i ∈ Sh, (if hle : i.2 ≤ idx.2 then
              (∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = (idx.1 - i.1, idx.2 - i.2),
                f.coeff p.1 * g.coeff p.2) * h.coeff i else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            split_ifs with hle
            · rw [hfg i hi hle]
            · rfl
        _ = ∑ t ∈ (Sf ×ˢ Sg) ×ˢ Sh with t.1.1 + t.1.2 + t.2 = idx,
              (f.coeff t.1.1 * g.coeff t.1.2) * h.coeff t.2 := by
            rw [Finset.sum_filter, Finset.sum_product_right]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_filter, Finset.sum_mul]
            split_ifs with hle
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hp : p.1 + p.2 = (idx.1 - i.1, idx.2 - i.2)
              · have hp' : p.1 + p.2 + i = idx := by
                  rw [hp]; ext <;> simp [sub_add_cancel, tsub_add_cancel_of_le hle]
                simp only [hp', ↓reduceIte]
                simp only [hp, ↓reduceIte]
              · have hp' : p.1 + p.2 + i ≠ idx := by
                  intro hsum; apply hp; ext <;> simp [← hsum]
                simp only [hp', ↓reduceIte]
                simp only [hp, ↓reduceIte, zero_mul]
            · symm
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              have hp' : p.1 + p.2 + i ≠ idx := fun hsum ↦ hle (by rw [← hsum]; simp)
              simp [hp']
    have rhs_eq : (f * (g * h)).coeff idx =
        ∑ t ∈ Sf ×ˢ (Sg ×ˢ Sh) with t.1 + (t.2.1 + t.2.2) = idx,
          f.coeff t.1 * (g.coeff t.2.1 * h.coeff t.2.2) := by
      rw [mul_coeff_eq_sum_of_bounds f (g * h) idx (df := df)
        (dg := bosonDeg idx - min (minDeg f) 0) (by omega) (by omega)]
      calc ∑ p ∈ Sf ×ˢ ((g * h).finite_deg (bosonDeg idx - min (minDeg f) 0)).toFinset
              with p.1 + p.2 = idx, f.coeff p.1 * (g * h).coeff p.2
          = ∑ i ∈ Sf, ∑ p ∈ ((g * h).finite_deg (bosonDeg idx - min (minDeg f) 0)).toFinset,
              if i + p = idx then f.coeff i * (g * h).coeff p else 0 := by
            rw [Finset.sum_filter, Finset.sum_product]
        _ = ∑ i ∈ Sf, (if hle : i.2 ≤ idx.2 then
              f.coeff i * (g * h).coeff (idx.1 - i.1, idx.2 - i.2) else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            split_ifs with hle
            · rw [Finset.sum_eq_single (idx.1 - i.1, idx.2 - i.2)]
              · have hadd : i + (idx.1 - i.1, idx.2 - i.2) = idx := by
                  ext <;> simp [add_sub_cancel, add_tsub_cancel_of_le hle]
                simp [hadd]
              · intro j _ hj
                have hne : i + j ≠ idx := by
                  intro hsum; apply hj; ext <;> simp [← hsum]
                simp [hne]
              · intro hnot
                by_cases h0 : (g * h).coeff (idx.1 - i.1, idx.2 - i.2) = 0
                · simp [h0]
                · exfalso; apply hnot
                  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
                  refine ⟨h0, ?_⟩
                  simp only [Sf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
                  have hmi : minDeg f ≤ bosonDeg i := minDeg_le hi.1
                  have hadd : i + (idx.1 - i.1, idx.2 - i.2) = idx := by
                    ext <;> simp [add_sub_cancel, add_tsub_cancel_of_le hle]
                  have := congrArg bosonDeg hadd
                  rw [bosonDeg_add] at this
                  omega
            · refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : i + j ≠ idx := fun hsum ↦ hle (by rw [← hsum]; simp)
              simp [hne]
        _ = ∑ i ∈ Sf, (if hle : i.2 ≤ idx.2 then
              f.coeff i * (∑ p ∈ Sg ×ˢ Sh with p.1 + p.2 = (idx.1 - i.1, idx.2 - i.2),
                g.coeff p.1 * h.coeff p.2) else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            split_ifs with hle
            · rw [hgh i hi hle]
            · rfl
        _ = ∑ t ∈ Sf ×ˢ (Sg ×ˢ Sh) with t.1 + (t.2.1 + t.2.2) = idx,
              f.coeff t.1 * (g.coeff t.2.1 * h.coeff t.2.2) := by
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_filter, Finset.mul_sum]
            split_ifs with hle
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hp : p.1 + p.2 = (idx.1 - i.1, idx.2 - i.2)
              · have hp' : i + (p.1 + p.2) = idx := by
                  rw [hp]; ext <;> simp [add_sub_cancel, add_tsub_cancel_of_le hle]
                simp only [hp', ↓reduceIte]
                simp only [hp, ↓reduceIte]
              · have hp' : i + (p.1 + p.2) ≠ idx := by
                  intro hsum; apply hp; ext <;> simp [← hsum]
                simp only [hp', ↓reduceIte]
                simp only [hp, ↓reduceIte, mul_zero]
            · symm
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              have hp' : i + (p.1 + p.2) ≠ idx := fun hsum ↦ hle (by rw [← hsum]; simp)
              simp [hp']
    rw [lhs_eq, rhs_eq]
    refine Finset.sum_nbij' (fun t ↦ (t.1.1, (t.1.2, t.2))) (fun t ↦ ((t.1, t.2.1), t.2.2))
      ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun t _ ↦ by simp [mul_assoc])
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨⟨ht.1.1.1, ⟨ht.1.1.2, ht.1.2⟩⟩, by rw [← add_assoc]; exact ht.2⟩
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨⟨⟨ht.1.1, ht.1.2.1⟩, ht.1.2.2⟩, by rw [add_assoc]; exact ht.2⟩
  one_mul f := by
    ext idx
    have h1min : (0 : ℤ) ≤ minDeg (1 : FormalBRSTSeries A n m) := zero_le_minDeg_one
    change ((1 : FormalBRSTSeries A n m) * f).coeff idx = f.coeff idx
    rw [mul_coeff_eq_sum_of_bounds 1 f idx
      (df := max (bosonDeg idx - minDeg f) 0) (dg := bosonDeg idx)
      (le_max_left _ _) (by omega)]
    rw [Finset.sum_filter, Finset.sum_product]
    by_cases h10 : (1 : GhostAlgebra A m) = 0
    · have : Subsingleton (GhostAlgebra A m) := subsingleton_of_zero_eq_one h10.symm
      exact Subsingleton.elim _ _
    · have h0mem : ((0, 0) : BosonIndex n m) ∈
          ((1 : FormalBRSTSeries A n m).finite_deg (max (bosonDeg idx - minDeg f) 0)).toFinset := by
        simp [one_coeff, h10]
      rw [Finset.sum_eq_single (0, 0)]
      · by_cases hf0 : f.coeff idx = 0
        · rw [hf0]
          simp only [one_coeff, ↓reduceIte, one_mul]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hj
          · have hjeq : j = idx := by ext <;> simp [← hj]
            rw [hjeq, hf0]
          · rfl
        · have hidx : idx ∈ (f.finite_deg (bosonDeg idx)).toFinset :=
            (f.finite_deg _).mem_toFinset.mpr ⟨hf0, le_rfl⟩
          rw [Finset.sum_eq_single idx]
          · simp
          · intro j _ hj
            have hne : ((0, 0) : BosonIndex n m) + j ≠ idx := by
              intro h; apply hj; ext <;> simp [← h]
            simp [hne]
          · intro hnot; exact False.elim (hnot hidx)
      · intro i _ hi; simp [one_coeff, hi]
      · intro hnot; exact False.elim (hnot h0mem)
  mul_one f := by
    ext idx
    have h1min : (0 : ℤ) ≤ minDeg (1 : FormalBRSTSeries A n m) := zero_le_minDeg_one
    change (f * (1 : FormalBRSTSeries A n m)).coeff idx = f.coeff idx
    rw [mul_coeff_eq_sum_of_bounds f 1 idx
      (df := bosonDeg idx) (dg := max (bosonDeg idx - minDeg f) 0)
      (by omega) (le_max_left _ _)]
    rw [Finset.sum_filter, Finset.sum_product_right]
    by_cases h10 : (1 : GhostAlgebra A m) = 0
    · have : Subsingleton (GhostAlgebra A m) := subsingleton_of_zero_eq_one h10.symm
      exact Subsingleton.elim _ _
    · have h0mem : ((0, 0) : BosonIndex n m) ∈
          ((1 : FormalBRSTSeries A n m).finite_deg (max (bosonDeg idx - minDeg f) 0)).toFinset := by
        simp [one_coeff, h10]
      rw [Finset.sum_eq_single (0, 0)]
      · by_cases hf0 : f.coeff idx = 0
        · rw [hf0]
          simp only [one_coeff, ↓reduceIte, mul_one]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hj
          · have hjeq : j = idx := by ext <;> simp [← hj]
            rw [hjeq, hf0]
          · rfl
        · have hidx : idx ∈ (f.finite_deg (bosonDeg idx)).toFinset :=
            (f.finite_deg _).mem_toFinset.mpr ⟨hf0, le_rfl⟩
          rw [Finset.sum_eq_single idx]
          · simp
          · intro j _ hj
            have hne : j + ((0, 0) : BosonIndex n m) ≠ idx := by
              intro h; apply hj; ext <;> simp [← h]
            simp [hne]
          · intro hnot; exact False.elim (hnot hidx)
      · intro i _ hi; simp [one_coeff, hi]
      · intro hnot; exact False.elim (hnot h0mem)

theorem monomial_mul_monomial (idx₁ idx₂ : BosonIndex n m) (u₁ u₂ : GhostAlgebra A m) :
    (monomial idx₁ u₁ : FormalBRSTSeries A n m) * monomial idx₂ u₂ =
      monomial (idx₁ + idx₂) (u₁ * u₂) := by
  ext idx
  by_cases hu₁ : u₁ = 0
  · subst hu₁; simp [monomial, mul_coeff]
  by_cases hu₂ : u₂ = 0
  · subst hu₂; simp [monomial, mul_coeff]
  have hm₁ := min_bosonDeg_le_minDeg_monomial idx₁ u₁
  have hm₂ := min_bosonDeg_le_minDeg_monomial idx₂ u₂
  rw [mul_coeff_eq_sum_of_bounds _ _ idx
    (df := max (bosonDeg idx₁) (bosonDeg idx - min (bosonDeg idx₂) 0))
    (dg := max (bosonDeg idx₂) (bosonDeg idx - min (bosonDeg idx₁) 0))
    (by omega) (by omega)]
  rw [Finset.sum_filter, Finset.sum_product]
  have hmem₁ : idx₁ ∈ ((monomial idx₁ u₁ : FormalBRSTSeries A n m).finite_deg
      (max (bosonDeg idx₁) (bosonDeg idx - min (bosonDeg idx₂) 0))).toFinset := by
    simp [monomial, hu₁]
  have hmem₂ : idx₂ ∈ ((monomial idx₂ u₂ : FormalBRSTSeries A n m).finite_deg
      (max (bosonDeg idx₂) (bosonDeg idx - min (bosonDeg idx₁) 0))).toFinset := by
    simp [monomial, hu₂]
  rw [Finset.sum_eq_single idx₁]
  · rw [Finset.sum_eq_single idx₂]
    · by_cases hidx : idx₁ + idx₂ = idx
      · subst hidx; simp [monomial]
      · have hidx' : idx ≠ idx₁ + idx₂ := Ne.symm hidx
        simp [monomial, hidx, hidx']
    · intro j _ hj; simp [monomial, hj]
    · intro hnot; exact False.elim (hnot hmem₂)
  · intro i _ hi; simp [monomial, hi]
  · intro hnot; exact False.elim (hnot hmem₁)

/-- Embed a scalar $a \in A$ into `FormalBRSTSeries A n m`. -/
noncomputable def ofCoeff (a : A) : FormalBRSTSeries A n m :=
  monomial (0, 0) (algebraMap A (GhostAlgebra A m) a)

theorem ofCoeff_def (a : A) :
    (ofCoeff a : FormalBRSTSeries A n m) =
      monomial (0, 0) (algebraMap A (GhostAlgebra A m) a) := by rfl

@[simp]
theorem ofCoeff_coeff_zero (a : A) :
    (ofCoeff a : FormalBRSTSeries A n m).coeff (0, 0) = algebraMap A (GhostAlgebra A m) a := by
  simp [ofCoeff]

theorem ofCoeff_coeff_of_ne {idx : BosonIndex n m} (h : idx ≠ (0, 0)) (a : A) :
    (ofCoeff a : FormalBRSTSeries A n m).coeff idx = 0 := by
  simp [ofCoeff, monomial_coeff_of_ne h]

/-- Embed a pure-ghost element $u \in \bigwedge^* A\{c, \bar{c}\}$ into `FormalBRSTSeries A n m`. -/
noncomputable def ofGhost (u : GhostAlgebra A m) : FormalBRSTSeries A n m :=
  monomial (0, 0) u

theorem ofGhost_def (u : GhostAlgebra A m) :
    (ofGhost u : FormalBRSTSeries A n m) = monomial (0, 0) u := by rfl

@[simp]
theorem ofGhost_coeff_zero (u : GhostAlgebra A m) :
    (ofGhost u : FormalBRSTSeries A n m).coeff (0, 0) = u := by
  simp [ofGhost]

theorem ofGhost_coeff_of_ne {idx : BosonIndex n m} (h : idx ≠ (0, 0)) (u : GhostAlgebra A m) :
    (ofGhost u : FormalBRSTSeries A n m).coeff idx = 0 := by
  simp [ofGhost, monomial_coeff_of_ne h]

@[simp]
theorem ofGhost_mul (u v : GhostAlgebra A m) :
    (ofGhost u : FormalBRSTSeries A n m) * ofGhost v = ofGhost (u * v) := by
  simp [ofGhost, monomial_mul_monomial]

/-- The formal parameter $h$ of degree $2$. -/
noncomputable def varH : FormalBRSTSeries A n m := monomial (1, 0) 1

theorem varH_def : (varH : FormalBRSTSeries A n m) = monomial (1, 0) 1 := by rfl

/-- The inverse formal parameter $h^{-1}$ of degree $-2$. -/
noncomputable def varHInv : FormalBRSTSeries A n m := monomial (-1, 0) 1

theorem varHInv_def : (varHInv : FormalBRSTSeries A n m) = monomial (-1, 0) 1 := by rfl

/-- The $j$-th bosonic coordinate $X^j$ ($j \in \{0, \dots, n+m-1\}$) of degree $1$. -/
noncomputable def varX (j : Fin (n + m)) : FormalBRSTSeries A n m :=
  monomial (0, Finsupp.single j 1) 1

theorem varX_def (j : Fin (n + m)) :
    (varX j : FormalBRSTSeries A n m) = monomial (0, Finsupp.single j 1) 1 := by rfl

/-- The $a$-th ghost variable $c^a$ of degree $0$. -/
noncomputable def varC (a : Fin m) : FormalBRSTSeries A n m := ofGhost (ghostC a)

theorem varC_def (a : Fin m) :
    (varC a : FormalBRSTSeries A n m) = ofGhost (ghostC a) := by rfl

/-- The $a$-th antighost variable $\bar{c}_a$ of degree $0$. -/
noncomputable def varCBar (a : Fin m) : FormalBRSTSeries A n m := ofGhost (ghostCBar a)

theorem varCBar_def (a : Fin m) :
    (varCBar a : FormalBRSTSeries A n m) = ofGhost (ghostCBar a) := by rfl

theorem one_eq_ofCoeff_one : (1 : FormalBRSTSeries A n m) = ofCoeff 1 := by
  simp [ofCoeff, one_def]

@[simp]
theorem varH_mul_varHInv : (varH : FormalBRSTSeries A n m) * varHInv = 1 := by
  simp [varH, varHInv, monomial_mul_monomial, one_def]

@[simp]
theorem varHInv_mul_varH : (varHInv : FormalBRSTSeries A n m) * varH = 1 := by
  simp [varH, varHInv, monomial_mul_monomial, one_def]

/-- Bosonic coordinate generators $X^i, X^j$ commute. -/
theorem varX_comm (i j : Fin (n + m)) :
    (varX i : FormalBRSTSeries A n m) * varX j = varX j * varX i := by
  simp [varX, monomial_mul_monomial, add_comm]

@[simp]
theorem varC_sq (a : Fin m) : (varC a : FormalBRSTSeries A n m) * varC a = 0 := by
  rw [varC, ofGhost_mul, ghostC_sq, ofGhost_def, monomial_zero]

@[simp]
theorem varCBar_sq (a : Fin m) : (varCBar a : FormalBRSTSeries A n m) * varCBar a = 0 := by
  rw [varCBar, ofGhost_mul, ghostCBar_sq, ofGhost_def, monomial_zero]

/-- The $\mathbb{Z}_2$-graded homogeneous submodules of `FormalBRSTSeries A n m`. -/
def paritySubmodule (p : ZMod 2) : Submodule A (FormalBRSTSeries A n m) where
  carrier := { f | ∀ idx, f.coeff idx ∈ ghostParity p }
  add_mem' {a b} ha hb idx := (ghostParity p).add_mem (ha idx) (hb idx)
  zero_mem' _ := (ghostParity p).zero_mem
  smul_mem' a {x} hx idx := by
    change a • x.coeff idx ∈ ghostParity p
    exact (ghostParity p).smul_mem a (hx idx)

@[simp]
theorem mem_paritySubmodule_iff {p : ZMod 2} {f : FormalBRSTSeries A n m} :
    f ∈ paritySubmodule p ↔ ∀ idx, f.coeff idx ∈ ghostParity p := Iff.rfl

/-- A monomial $u \cdot h^\alpha X^\beta$ inherits the $\mathbb{Z}_2$-parity of $u$. -/
theorem monomial_mem_paritySubmodule {p : ZMod 2} (idx : BosonIndex n m)
    {u : GhostAlgebra A m} (hu : u ∈ ghostParity p) :
    (monomial idx u : FormalBRSTSeries A n m) ∈ paritySubmodule p := by
  intro i
  by_cases h : i = idx
  · subst h; simpa using hu
  · simp [monomial, h]

/-- The multiplicative identity $1 \in R$ has even parity. -/
theorem one_mem_paritySubmodule_zero :
    (1 : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
  rw [one_def]
  exact monomial_mem_paritySubmodule (0, 0) one_mem_ghostParity_zero

/-- Multiplication on `FormalBRSTSeries A n m` adds $\mathbb{Z}_2$-parities. -/
theorem mul_mem_paritySubmodule {p q : ZMod 2} {f g : FormalBRSTSeries A n m}
    (hf : f ∈ paritySubmodule p) (hg : g ∈ paritySubmodule q) :
    f * g ∈ paritySubmodule (p + q) := by
  intro idx
  rw [mul_coeff]
  exact (ghostParity (p + q)).sum_mem fun r _ ↦ mul_mem_ghostParity (hf r.1) (hg r.2)

/-- Scalar coefficients `ofCoeff a` have even parity. -/
theorem ofCoeff_mem_paritySubmodule_zero (a : A) :
    (ofCoeff a : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
  monomial_mem_paritySubmodule (0, 0) (algebraMap_mem_ghostParity_zero a)

/-- Pure-ghost embeddings `ofGhost u` preserve parity. -/
theorem ofGhost_mem_paritySubmodule {p : ZMod 2} {u : GhostAlgebra A m} (hu : u ∈ ghostParity p) :
    (ofGhost u : FormalBRSTSeries A n m) ∈ paritySubmodule p :=
  monomial_mem_paritySubmodule (0, 0) hu

/-- The formal parameter $h$ has even parity. -/
theorem varH_mem_paritySubmodule_zero :
    (varH : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
  monomial_mem_paritySubmodule (1, 0) one_mem_ghostParity_zero

/-- The inverse formal parameter $h^{-1}$ has even parity. -/
theorem varHInv_mem_paritySubmodule_zero :
    (varHInv : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
  monomial_mem_paritySubmodule (-1, 0) one_mem_ghostParity_zero

/-- Every bosonic coordinate $X^j$ has even parity. -/
theorem varX_mem_paritySubmodule_zero (j : Fin (n + m)) :
    (varX j : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
  monomial_mem_paritySubmodule (0, Finsupp.single j 1) one_mem_ghostParity_zero

/-- Every ghost variable $c^a$ has odd parity. -/
theorem varC_mem_paritySubmodule_one (a : Fin m) :
    (varC a : FormalBRSTSeries A n m) ∈ paritySubmodule 1 :=
  monomial_mem_paritySubmodule (0, 0) (ghostC_mem_parity_one a)

/-- Every antighost variable $\bar{c}_a$ has odd parity. -/
theorem varCBar_mem_paritySubmodule_one (a : Fin m) :
    (varCBar a : FormalBRSTSeries A n m) ∈ paritySubmodule 1 :=
  monomial_mem_paritySubmodule (0, 0) (ghostCBar_mem_parity_one a)

/-- Elements of `paritySubmodule 0` commute with every element of `FormalBRSTSeries A n m`. -/
theorem commute_of_mem_paritySubmodule_zero {f : FormalBRSTSeries A n m}
    (hf : f ∈ paritySubmodule 0) (g : FormalBRSTSeries A n m) : Commute f g := by
  ext idx
  let df := bosonDeg idx - minDeg g
  let dg := bosonDeg idx - minDeg f
  rw [mul_coeff_eq_sum_of_bounds f g idx (df := df) (dg := dg) le_rfl le_rfl]
  rw [mul_coeff_eq_sum_of_bounds g f idx (df := dg) (dg := df) le_rfl le_rfl]
  refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  intro p _
  exact (commute_of_mem_ghostParity_zero_left (hf p.1) (g.coeff p.2)).eq

/-- The formal parameter $h$ commutes with every element of `FormalBRSTSeries A n m`. -/
theorem varH_comm (f : FormalBRSTSeries A n m) : Commute (varH : FormalBRSTSeries A n m) f :=
  commute_of_mem_paritySubmodule_zero varH_mem_paritySubmodule_zero f

/-- Canonical $A$-algebra structure on `FormalBRSTSeries A n m`. -/
noncomputable instance : Algebra A (FormalBRSTSeries A n m) where
  algebraMap :=
    { toFun := ofCoeff
      map_one' := by simp [ofCoeff, one_def]
      map_mul' := fun a b ↦ by
        simp [ofCoeff, monomial_mul_monomial]
      map_zero' := by ext idx; simp [ofCoeff, monomial]
      map_add' := fun a b ↦ by
        ext idx
        by_cases h : idx = (0, 0)
        · subst h; simp [ofCoeff, monomial]
        · simp [ofCoeff, monomial, h] }
  commutes' a f := commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero a) f
  smul_def' a f := by
    ext idx
    change (a • f).coeff idx = (ofCoeff a * f).coeff idx
    have hm := min_bosonDeg_le_minDeg_monomial (A := A) (n := n) (m := m) (0, 0)
      (algebraMap A (GhostAlgebra A m) a)
    rw [mul_coeff_eq_sum_of_bounds (ofCoeff a) f idx
      (df := max (bosonDeg idx - minDeg f) 0) (dg := bosonDeg idx)
      (le_max_left _ _) (by simpa [ofCoeff] using hm)]
    rw [Finset.sum_filter, Finset.sum_product]
    by_cases ha0 : algebraMap A (GhostAlgebra A m) a = 0
    · rw [smul_coeff, Algebra.smul_def', ha0, zero_mul]
      simp [ofCoeff, ha0, monomial]
    · have mem0 : ((0, 0) : BosonIndex n m) ∈
          ((ofCoeff a).finite_deg (max (bosonDeg idx - minDeg f) 0)).toFinset := by
        simp [ofCoeff, monomial, ha0]
      rw [Finset.sum_eq_single (0, 0)]
      · by_cases hf0 : f.coeff idx = 0
        · rw [smul_coeff, hf0, smul_zero]
          simp only [ofCoeff, monomial_coeff_self]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hj
          · have hjeq : j = idx := by ext <;> simp [← hj]
            rw [hjeq, hf0, mul_zero]
          · rfl
        · have hidx : idx ∈ (f.finite_deg (bosonDeg idx)).toFinset :=
            (f.finite_deg _).mem_toFinset.mpr ⟨hf0, le_rfl⟩
          rw [Finset.sum_eq_single idx]
          · have h0idx : ((0, 0) : BosonIndex n m) + idx = idx := by ext <;> simp
            rw [h0idx]
            simp only [ofCoeff, monomial_coeff_self, ↓reduceIte,
              smul_coeff, Algebra.smul_def']
          · intro j _ hj
            have hne : ((0, 0) : BosonIndex n m) + j ≠ idx := by
              intro h; apply hj; ext <;> simp [← h]
            simp [hne]
          · intro hnot; exact False.elim (hnot hidx)
      · intro i _ hi; simp [ofCoeff, monomial, hi]
      · intro hnot; exact False.elim (hnot mem0)

theorem algebraMap_eq_ofCoeff (a : A) :
    algebraMap A (FormalBRSTSeries A n m) a = ofCoeff a := by rfl

/-- Any two elements of `paritySubmodule 1` anticommute in `FormalBRSTSeries A n m`. -/
theorem anticommute_of_mem_paritySubmodule_one {f g : FormalBRSTSeries A n m}
    (hf : f ∈ paritySubmodule 1) (hg : g ∈ paritySubmodule 1) : f * g = -(g * f) := by
  ext idx
  rw [neg_coeff]
  let df := bosonDeg idx - minDeg g
  let dg := bosonDeg idx - minDeg f
  rw [mul_coeff_eq_sum_of_bounds f g idx (df := df) (dg := dg) le_rfl le_rfl]
  rw [mul_coeff_eq_sum_of_bounds g f idx (df := dg) (dg := df) le_rfl le_rfl]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  intro p _
  exact anticommute_of_mem_ghostParity_one (hf p.1) (hg p.2)

/-- Coefficientwise homogeneous parity projection $R \to_A R$. -/
noncomputable def parityProjLinear (p : ZMod 2) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m where
  toFun f :=
    { coeff := fun idx ↦ Superalgebra.proj (ghostParity (A := A) (m := m)) p (f.coeff idx)
      finite_deg := fun k ↦ (f.finite_deg k).subset fun idx hidx ↦
        ⟨fun hf0 ↦ hidx.1 (by simp [hf0]), hidx.2⟩ }
  map_add' f g := by ext idx; simp [map_add]
  map_smul' a f := by ext idx; simp [map_smul]

/-- Homogeneous parity projection lands in `paritySubmodule p`. -/
theorem parityProjLinear_mem (p : ZMod 2) (f : FormalBRSTSeries A n m) :
    parityProjLinear p f ∈ paritySubmodule p := fun idx ↦
  Superalgebra.proj_mem (ghostParity (A := A) (m := m)) p (f.coeff idx)

/-- Internal $\mathbb{Z}_2$-graded direct sum decomposition $R = R_0 \oplus R_1$. -/
noncomputable instance instDirectSumDecompositionParitySubmodule :
    DirectSum.Decomposition (paritySubmodule (A := A) (n := n) (m := m)) :=
  DirectSum.Decomposition.ofLinearMap (paritySubmodule (A := A) (n := n) (m := m))
    ((DirectSum.lof A (ZMod 2) (fun i ↦ ↥(paritySubmodule (A := A) (n := n) (m := m) i)) 0).comp
      ((parityProjLinear 0).codRestrict (paritySubmodule 0) (parityProjLinear_mem 0)) +
     (DirectSum.lof A (ZMod 2) (fun i ↦ ↥(paritySubmodule (A := A) (n := n) (m := m) i)) 1).comp
      ((parityProjLinear 1).codRestrict (paritySubmodule 1) (parityProjLinear_mem 1)))
    (LinearMap.ext fun f ↦ by
      ext idx
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.codRestrict_apply, LinearMap.id_apply, add_coeff]
      exact Superalgebra.proj_zero_add_proj_one (ghostParity (A := A) (m := m)) (f.coeff idx))
    (DirectSum.linearMap_ext A fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have h0 : (parityProjLinear 0).codRestrict (paritySubmodule 0) (parityProjLinear_mem 0)
            (y : FormalBRSTSeries A n m) = y := by
          ext idx
          exact Superalgebra.proj_of_mem_same (ghostParity (A := A) (m := m)) (y.2 idx)
        have h1 : (parityProjLinear 1).codRestrict (paritySubmodule 1) (parityProjLinear_mem 1)
            (y : FormalBRSTSeries A n m) = 0 := by
          ext idx
          exact Superalgebra.proj_of_mem_ne (ghostParity (A := A) (m := m)) (y.2 idx) (by decide)
        rw [h0, h1, map_zero, add_zero]
      · have h0 : (parityProjLinear 0).codRestrict (paritySubmodule 0) (parityProjLinear_mem 0)
            (y : FormalBRSTSeries A n m) = 0 := by
          ext idx
          exact Superalgebra.proj_of_mem_ne (ghostParity (A := A) (m := m)) (y.2 idx) (by decide)
        have h1 : (parityProjLinear 1).codRestrict (paritySubmodule 1) (parityProjLinear_mem 1)
            (y : FormalBRSTSeries A n m) = y := by
          ext idx
          exact Superalgebra.proj_of_mem_same (ghostParity (A := A) (m := m)) (y.2 idx)
        rw [h0, h1, map_zero, zero_add])

/-- Multiplicative $\mathbb{Z}_2$-grading on `FormalBRSTSeries A n m`. -/
instance instGradedMonoidParitySubmodule :
    SetLike.GradedMonoid (paritySubmodule (A := A) (n := n) (m := m)) where
  one_mem := one_mem_paritySubmodule_zero
  mul_mem {_ _ _ _} hf hg := mul_mem_paritySubmodule hf hg

/-- $\mathbb{Z}_2$-graded $A$-algebra structure on `FormalBRSTSeries A n m`. -/
noncomputable instance instGradedAlgebraParitySubmodule :
    GradedAlgebra (paritySubmodule (A := A) (n := n) (m := m)) where

/-- Supercommutative ring structure on `FormalBRSTSeries A n m`. -/
instance instIsSuperCommutativeParitySubmodule :
    Superalgebra.IsSuperCommutative (paritySubmodule (A := A) (n := n) (m := m)) where
  mul_comm_koszul {i j f g} hf hg := by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · simp only [Superalgebra.koszulSign_zero_left, one_smul]
      exact (commute_of_mem_paritySubmodule_zero hf g).eq
    · rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · simp only [Superalgebra.koszulSign_zero_right, one_smul]
        exact (commute_of_mem_paritySubmodule_zero hg f).symm.eq
      · simp only [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
        exact anticommute_of_mem_paritySubmodule_one hf hg


end FormalBRSTSeries

end FormalBRSTSeries

end Papers.arxiv_2609_05872
