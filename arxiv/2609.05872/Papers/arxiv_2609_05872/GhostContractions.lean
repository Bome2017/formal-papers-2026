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

public import Papers.arxiv_2609_05872.SymmetryIdentities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Grassmann Interior Contractions, Series Lifts, and Odd Exponential Chain Rule

Develops the Grassmann interior contraction infrastructure underlying the odd BRST derivations
$Q_C$ and $Q_D$ in Section 4 of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing Independence"
(`arXiv:2609.05872v1`):

* Left interior contractions `ghostContractC` ($\iota_{\partial / \partial c^a}$) and
  `ghostContractCBar` ($\iota_{\partial / \partial \bar{c}_a}$) on `GhostAlgebra A m`, their
  graded Leibniz rules, parity shifts, anticommutativity, and action on ordered products;
* The normally ordered spanning submodule `ghostOrderedSpan` (`mem_ghostOrderedSpan`);
* Coefficientwise parity involution `seriesInvolute` and contraction lifts `liftContractC`,
  `liftContractCBar` on `FormalBRSTSeries A n m`;
* General exponential chain rule `oddDeriv_expSeries` for filtration-bounded odd derivations on
  even elements $\theta \in F_1 \cap R_0$.

## Main declarations

* `ghostContractC`, `ghostContractCBar`: Grassmann interior contractions on `GhostAlgebra A m`.
* `ghostOrderedSpan`, `mem_ghostOrderedSpan`: normally ordered Grassmann product spanning theorem.
* `seriesInvolute`, `liftGhostLinear`, `liftContractC`, `liftContractCBar`: completed series lifts.
* `oddDeriv_expSeries`: exponential chain rule for odd derivations.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Definitions 4.8 and 4.12 (lines 519--535, 629--644) and Section 5 exponential chain rules
  (lines 889--965) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section GhostContractions

variable {A : Type*} [CommRing A] {m : ℕ}

/-- Left interior contraction $\iota_{\partial / \partial c^a}$ on `GhostAlgebra A m`. -/
noncomputable def ghostContractC (a : Fin m) : GhostAlgebra A m →ₗ[A] GhostAlgebra A m :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (m + m) → A)))
    ((ghostGenBasis A m).coord (Fin.castAdd m a))

/-- Left interior contraction $\iota_{\partial / \partial \bar{c}_a}$ on `GhostAlgebra A m`. -/
noncomputable def ghostContractCBar (a : Fin m) : GhostAlgebra A m →ₗ[A] GhostAlgebra A m :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (m + m) → A)))
    ((ghostGenBasis A m).coord (Fin.natAdd m a))

@[simp]
theorem ghostContractC_algebraMap (a : Fin m) (r : A) :
    ghostContractC a (algebraMap A (GhostAlgebra A m) r) = 0 := by
  simp [ghostContractC]

@[simp]
theorem ghostContractCBar_algebraMap (a : Fin m) (r : A) :
    ghostContractCBar a (algebraMap A (GhostAlgebra A m) r) = 0 := by
  simp [ghostContractCBar]

@[simp]
theorem ghostContractC_one (a : Fin m) :
    ghostContractC a (1 : GhostAlgebra A m) = 0 := by
  simpa using ghostContractC_algebraMap a (1 : A)

@[simp]
theorem ghostContractCBar_one (a : Fin m) :
    ghostContractCBar a (1 : GhostAlgebra A m) = 0 := by
  simpa using ghostContractCBar_algebraMap a (1 : A)

@[simp]
theorem ghostContractC_ghostC (a b : Fin m) :
    ghostContractC a (ghostC b : GhostAlgebra A m) = if b = a then 1 else 0 := by
  rw [ghostContractC, ghostC_eq_iota_basis, CliffordAlgebra.contractLeft_ι,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Algebra.algebraMap_eq_smul_one]
  by_cases hba : b = a
  · subst hba; simp
  · have hne : Fin.castAdd m b ≠ Fin.castAdd m a := fun h ↦
      hba (Fin.castAdd_injective m m h)
    simp only [hne, hba, ↓reduceIte, zero_smul]

@[simp]
theorem ghostContractC_ghostCBar (a b : Fin m) :
    ghostContractC a (ghostCBar b : GhostAlgebra A m) = 0 := by
  rw [ghostContractC, ghostCBar_eq_iota_basis, CliffordAlgebra.contractLeft_ι,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hne : Fin.natAdd m b ≠ Fin.castAdd m a := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  simp only [hne, ↓reduceIte, map_zero]

@[simp]
theorem ghostContractCBar_ghostC (a b : Fin m) :
    ghostContractCBar a (ghostC b : GhostAlgebra A m) = 0 := by
  rw [ghostContractCBar, ghostC_eq_iota_basis, CliffordAlgebra.contractLeft_ι,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hne : Fin.castAdd m b ≠ Fin.natAdd m a := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp only [hne, ↓reduceIte, map_zero]

@[simp]
theorem ghostContractCBar_ghostCBar (a b : Fin m) :
    ghostContractCBar a (ghostCBar b : GhostAlgebra A m) = if b = a then 1 else 0 := by
  rw [ghostContractCBar, ghostCBar_eq_iota_basis, CliffordAlgebra.contractLeft_ι,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Algebra.algebraMap_eq_smul_one]
  by_cases hba : b = a
  · subst hba; simp
  · have hne : Fin.natAdd m b ≠ Fin.natAdd m a := by
      intro h
      apply hba
      ext
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      omega
    simp only [hne, hba, ↓reduceIte, zero_smul]

theorem ghostContractC_mul (a : Fin m) (u v : GhostAlgebra A m) :
    ghostContractC a (u * v) = ghostContractC a u * v + ghostInvolute u * ghostContractC a v := by
  rw [ghostContractC, ghostInvolute_def]
  exact CliffordAlgebra.contractLeft_mul _ u v

theorem ghostContractCBar_mul (a : Fin m) (u v : GhostAlgebra A m) :
    ghostContractCBar a (u * v) =
      ghostContractCBar a u * v + ghostInvolute u * ghostContractCBar a v := by
  rw [ghostContractCBar, ghostInvolute_def]
  exact CliffordAlgebra.contractLeft_mul _ u v

theorem ghostInvolute_ghostContractC (a : Fin m) (u : GhostAlgebra A m) :
    ghostInvolute (ghostContractC a u) = -ghostContractC a (ghostInvolute u) := by
  rw [ghostContractC, ghostInvolute_def]
  exact CliffordAlgebra.involute_contractLeft _ u

theorem ghostInvolute_ghostContractCBar (a : Fin m) (u : GhostAlgebra A m) :
    ghostInvolute (ghostContractCBar a u) = -ghostContractCBar a (ghostInvolute u) := by
  rw [ghostContractCBar, ghostInvolute_def]
  exact CliffordAlgebra.involute_contractLeft _ u

theorem ghostContractC_mem_ghostParity (a : Fin m) {p : ZMod 2} {u : GhostAlgebra A m}
    (hu : u ∈ ghostParity p) :
    ghostContractC a u ∈ ghostParity (p + 1) := by
  rw [ghostParity_def] at hu ⊢
  exact CliffordAlgebra.contractLeft_mem_evenOdd _ hu

theorem ghostContractCBar_mem_ghostParity (a : Fin m) {p : ZMod 2} {u : GhostAlgebra A m}
    (hu : u ∈ ghostParity p) :
    ghostContractCBar a u ∈ ghostParity (p + 1) := by
  rw [ghostParity_def] at hu ⊢
  exact CliffordAlgebra.contractLeft_mem_evenOdd _ hu

private theorem contractLeft_anticomm_zero
    (d₁ d₂ : Module.Dual A (Fin (m + m) → A)) (u : GhostAlgebra A m) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (m + m) → A))) d₁
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (m + m) → A))) d₂ u) +
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (m + m) → A))) d₂
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin (m + m) → A))) d₁ u) = 0 := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy =>
    simp only [map_add]
    calc _ = (CliffordAlgebra.contractLeft d₁ (CliffordAlgebra.contractLeft d₂ x) +
              CliffordAlgebra.contractLeft d₂ (CliffordAlgebra.contractLeft d₁ x)) +
             (CliffordAlgebra.contractLeft d₁ (CliffordAlgebra.contractLeft d₂ y) +
              CliffordAlgebra.contractLeft d₂ (CliffordAlgebra.contractLeft d₁ y)) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | ι_mul x v hx =>
    simp only [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul]
    have hmul :
        CliffordAlgebra.ι (0 : QuadraticForm A (Fin (m + m) → A)) v *
          CliffordAlgebra.contractLeft d₁ (CliffordAlgebra.contractLeft d₂ x) +
        CliffordAlgebra.ι (0 : QuadraticForm A (Fin (m + m) → A)) v *
          CliffordAlgebra.contractLeft d₂ (CliffordAlgebra.contractLeft d₁ x) = 0 := by
      rw [← mul_add, hx, mul_zero]
    calc _ = (d₂ v • CliffordAlgebra.contractLeft d₁ x -
              d₂ v • CliffordAlgebra.contractLeft d₁ x) +
             (d₁ v • CliffordAlgebra.contractLeft d₂ x -
              d₁ v • CliffordAlgebra.contractLeft d₂ x) +
             (CliffordAlgebra.ι 0 v *
                CliffordAlgebra.contractLeft d₁ (CliffordAlgebra.contractLeft d₂ x) +
              CliffordAlgebra.ι 0 v *
                CliffordAlgebra.contractLeft d₂ (CliffordAlgebra.contractLeft d₁ x)) := by abel
      _ = 0 := by rw [sub_self, sub_self, hmul, add_zero, add_zero]

theorem ghostContractCBar_anticomm (a b : Fin m) (u : GhostAlgebra A m) :
    ghostContractCBar a (ghostContractCBar b u) +
      ghostContractCBar b (ghostContractCBar a u) = 0 :=
  contractLeft_anticomm_zero _ _ u

/-- Moving an antighost $\bar{c}_b$ past an ordered product $c^{s_0} \cdots c^{s_{M-1}}$ picks up
the Koszul sign $(-1)^M$. -/
theorem ghostCBar_mul_ghostCProd (b : Fin m) :
    ∀ {M : ℕ} (s : Fin M → Fin m),
      (ghostCBar b : GhostAlgebra A m) * ghostCProd s =
        (-1 : A) ^ M • (ghostCProd s * ghostCBar b)
  | 0, _ => by simp [ghostCProd_zero]
  | M + 1, s => by
    have hanti : (ghostCBar b : GhostAlgebra A m) * ghostC (s 0) =
        -(ghostC (s 0) * ghostCBar b) :=
      anticommute_of_mem_ghostParity_one (ghostCBar_mem_parity_one b) (ghostC_mem_parity_one (s 0))
    calc (ghostCBar b : GhostAlgebra A m) * ghostCProd s
        = (ghostCBar b * ghostC (s 0)) * ghostCProd (s ∘ Fin.succ) := by
            rw [ghostCProd_succ, mul_assoc]
      _ = -(ghostC (s 0) * (ghostCBar b * ghostCProd (s ∘ Fin.succ))) := by
            rw [hanti, neg_mul, mul_assoc]
      _ = -((-1 : A) ^ M • (ghostCProd s * ghostCBar b)) := by
            rw [ghostCBar_mul_ghostCProd b (s ∘ Fin.succ), mul_smul_comm, ← mul_assoc,
              ← ghostCProd_succ]
      _ = (-1 : A) ^ (M + 1) • (ghostCProd s * ghostCBar b) := by
            rw [pow_succ', neg_one_mul, neg_smul]

@[simp]
theorem ghostInvolute_ghostCProd :
    ∀ {M : ℕ} (s : Fin M → Fin m),
      ghostInvolute (ghostCProd s : GhostAlgebra A m) = (-1 : A) ^ M • ghostCProd s
  | 0, _ => by simp [ghostCProd_zero]
  | M + 1, s => by
    calc ghostInvolute (ghostCProd s : GhostAlgebra A m)
        = (-ghostC (s 0)) * ((-1 : A) ^ M • ghostCProd (s ∘ Fin.succ)) := by
            rw [ghostCProd_succ, map_mul, ghostInvolute_ghostC,
              ghostInvolute_ghostCProd (s ∘ Fin.succ)]
      _ = -((-1 : A) ^ M • ghostCProd s) := by
            rw [neg_mul, mul_smul_comm, ← ghostCProd_succ]
      _ = (-1 : A) ^ (M + 1) • ghostCProd s := by
            rw [pow_succ', neg_one_mul, neg_smul]

@[simp]
theorem ghostContractC_ghostCBarProd (a : Fin m) :
    ∀ {M : ℕ} (t : Fin M → Fin m),
      ghostContractC a (ghostCBarProd t : GhostAlgebra A m) = 0
  | 0, _ => by simp [ghostCBarProd_zero]
  | M + 1, t => by
    rw [ghostCBarProd_succ, ghostContractC_mul, ghostContractC_ghostCBar,
      ghostContractC_ghostCBarProd a (t ∘ Fin.succ), zero_mul, mul_zero, add_zero]

@[simp]
theorem ghostContractCBar_ghostCProd (b : Fin m) :
    ∀ {M : ℕ} (s : Fin M → Fin m),
      ghostContractCBar b (ghostCProd s : GhostAlgebra A m) = 0
  | 0, _ => by simp [ghostCProd_zero]
  | M + 1, s => by
    rw [ghostCProd_succ, ghostContractCBar_mul, ghostContractCBar_ghostC,
      ghostContractCBar_ghostCProd b (s ∘ Fin.succ), zero_mul, mul_zero, add_zero]

theorem ghostContractC_ghostCProd (a : Fin m) :
    ∀ {M : ℕ} (s : Fin (M + 1) → Fin m),
      ghostContractC a (ghostCProd s : GhostAlgebra A m) =
        ∑ k : Fin (M + 1),
          if s k = a then (-1 : A) ^ (k : ℕ) • ghostCProd (s ∘ k.succAbove) else 0
  | 0, s => by
    rw [Fin.sum_univ_one, ghostCProd_succ, ghostContractC_mul]
    simp [ghostCProd_zero]
  | M + 1, s => by
    rw [ghostCProd_succ, ghostContractC_mul, ghostContractC_ghostC, ghostInvolute_ghostC]
    have ih := ghostContractC_ghostCProd a (s ∘ Fin.succ)
    rw [ih, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Function.comp_apply]
      split_ifs with hk
      · have h0 : k.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
        have htail : (s ∘ k.succ.succAbove) ∘ Fin.succ = (s ∘ Fin.succ) ∘ k.succAbove := by
          ext x; simp [Function.comp_apply, Fin.succ_succAbove_succ]
        calc (-ghostC (s 0)) * ((-1 : A) ^ (k : ℕ) • ghostCProd ((s ∘ Fin.succ) ∘ k.succAbove))
            = -((-1 : A) ^ (k : ℕ) •
                (ghostC (s 0) * ghostCProd ((s ∘ Fin.succ) ∘ k.succAbove))) := by
                rw [neg_mul, mul_smul_comm]
          _ = (-1 : A) ^ (k.succ : ℕ) • ghostCProd (s ∘ k.succ.succAbove) := by
                rw [ghostCProd_succ, Function.comp_apply, h0, htail, Fin.val_succ,
                  pow_succ', neg_one_mul, neg_smul]
      · simp

theorem ghostContractCBar_ghostCBarProd (b : Fin m) :
    ∀ {M : ℕ} (t : Fin (M + 1) → Fin m),
      ghostContractCBar b (ghostCBarProd t : GhostAlgebra A m) =
        ∑ k : Fin (M + 1),
          if t k = b then (-1 : A) ^ (k : ℕ) • ghostCBarProd (t ∘ k.succAbove) else 0
  | 0, t => by
    rw [Fin.sum_univ_one, ghostCBarProd_succ, ghostContractCBar_mul]
    simp [ghostCBarProd_zero]
  | M + 1, t => by
    rw [ghostCBarProd_succ, ghostContractCBar_mul, ghostContractCBar_ghostCBar,
      ghostInvolute_ghostCBar]
    have ih := ghostContractCBar_ghostCBarProd b (t ∘ Fin.succ)
    rw [ih, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Function.comp_apply]
      split_ifs with hk
      · have h0 : k.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
        have htail : (t ∘ k.succ.succAbove) ∘ Fin.succ = (t ∘ Fin.succ) ∘ k.succAbove := by
          ext x; simp [Function.comp_apply, Fin.succ_succAbove_succ]
        calc (-ghostCBar (t 0)) *
              ((-1 : A) ^ (k : ℕ) • ghostCBarProd ((t ∘ Fin.succ) ∘ k.succAbove))
            = -((-1 : A) ^ (k : ℕ) •
                (ghostCBar (t 0) * ghostCBarProd ((t ∘ Fin.succ) ∘ k.succAbove))) := by
                rw [neg_mul, mul_smul_comm]
          _ = (-1 : A) ^ (k.succ : ℕ) • ghostCBarProd (t ∘ k.succ.succAbove) := by
                rw [ghostCBarProd_succ, Function.comp_apply, h0, htail, Fin.val_succ,
                  pow_succ', neg_one_mul, neg_smul]
      · simp

/-- Submodule of `GhostAlgebra B m` spanned by normally ordered products
$c^{s_0} \cdots c^{s_{M_1 - 1}} \bar{c}_{t_0} \cdots \bar{c}_{t_{M_2 - 1}}$. -/
noncomputable def ghostOrderedSpan (B : Type*) [CommRing B] (m : ℕ) :
    Submodule B (GhostAlgebra B m) :=
  Submodule.span B
    { w : GhostAlgebra B m |
      ∃ (M₁ M₂ : ℕ) (s : Fin M₁ → Fin m) (t : Fin M₂ → Fin m),
        w = ghostCProd s * ghostCBarProd t }

theorem ghostOrderedSpan_def (B : Type*) [CommRing B] (m : ℕ) :
    ghostOrderedSpan B m =
      Submodule.span B
        { w : GhostAlgebra B m |
          ∃ (M₁ M₂ : ℕ) (s : Fin M₁ → Fin m) (t : Fin M₂ → Fin m),
            w = ghostCProd s * ghostCBarProd t } := by rfl

/-- Every element of `GhostAlgebra A m` is an $A$-linear combination of normally ordered products
`ghostCProd s * ghostCBarProd t`. -/
theorem mem_ghostOrderedSpan (u : GhostAlgebra A m) : u ∈ ghostOrderedSpan A m := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : (1 : GhostAlgebra A m) ∈ ghostOrderedSpan A m :=
      Submodule.subset_span
        ⟨0, 0, Fin.elim0, Fin.elim0, by simp [ghostCProd_zero, ghostCBarProd_zero]⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (ghostOrderedSpan A m).smul_mem r h1
  | add x y hx hy => exact (ghostOrderedSpan A m).add_mem hx hy
  | ι_mul x v hx =>
    have hv : v = ∑ i : Fin (m + m), v i • ghostGenBasis A m i := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, ghostGenBasis_apply]
    have hι : CliffordAlgebra.ι (0 : QuadraticForm A (Fin (m + m) → A)) v =
        (∑ a : Fin m, v (Fin.castAdd m a) • (ghostC a : GhostAlgebra A m)) +
        (∑ b : Fin m, v (Fin.natAdd m b) • (ghostCBar b : GhostAlgebra A m)) := by
      conv_lhs => rw [hv]
      rw [map_sum, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, ← ghostC_eq_iota_basis]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, ← ghostCBar_eq_iota_basis]
    rw [hι, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (ghostOrderedSpan A m).add_mem
      (Submodule.sum_mem _ fun a _ ↦ ?_)
      (Submodule.sum_mem _ fun b _ ↦ ?_)
    · rw [smul_mul_assoc]
      refine (ghostOrderedSpan A m).smul_mem _ ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨M₁, M₂, s, t, rfl⟩
        let s' : Fin (M₁ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) a s
        refine Submodule.subset_span ⟨M₁ + 1, M₂, s', t, ?_⟩
        rw [← mul_assoc, ghostCProd_succ]
        rfl
      · simp
      · intro y₁ y₂ _ _ ih₁ ih₂; rw [mul_add]; exact (ghostOrderedSpan A m).add_mem ih₁ ih₂
      · intro r y _ ihy; rw [mul_smul_comm]; exact (ghostOrderedSpan A m).smul_mem r ihy
    · rw [smul_mul_assoc]
      refine (ghostOrderedSpan A m).smul_mem _ ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨M₁, M₂, s, t, rfl⟩
        let t' : Fin (M₂ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) b t
        rw [← mul_assoc, ghostCBar_mul_ghostCProd b s, smul_mul_assoc, mul_assoc]
        refine (ghostOrderedSpan A m).smul_mem ((-1 : A) ^ M₁) ?_
        refine Submodule.subset_span ⟨M₁, M₂ + 1, s, t', ?_⟩
        rw [ghostCBarProd_succ]
        rfl
      · simp
      · intro y₁ y₂ _ _ ih₁ ih₂; rw [mul_add]; exact (ghostOrderedSpan A m).add_mem ih₁ ih₂
      · intro r y _ ihy; rw [mul_smul_comm]; exact (ghostOrderedSpan A m).smul_mem r ihy

end GhostContractions

section SeriesContractionLifts

variable {A : Type*} [CommRing A] {n m : ℕ}

/-- Coefficientwise $\mathbb{Z}_2$-parity involution $(-1)^{|\cdot|}$ on
`FormalBRSTSeries A n m`. -/
noncomputable def seriesInvolute : FormalBRSTSeries A n m →ₐ[A] FormalBRSTSeries A n m where
  toFun f :=
    { coeff := fun idx ↦ ghostInvolute (f.coeff idx)
      finite_deg := fun k ↦ (f.finite_deg k).subset fun idx hidx ↦
        ⟨fun hf0 ↦ hidx.1 (by simp [hf0]), hidx.2⟩ }
  map_one' := by
    ext idx
    by_cases h : idx = (0, 0)
    · subst h; simp [one_coeff]
    · simp [one_coeff, h]
  map_mul' f g := by
    ext idx
    let f' : FormalBRSTSeries A n m :=
      { coeff := fun i ↦ ghostInvolute (f.coeff i)
        finite_deg := fun k ↦ (f.finite_deg k).subset fun i hi ↦
          ⟨fun h0 ↦ hi.1 (by simp [h0]), hi.2⟩ }
    let g' : FormalBRSTSeries A n m :=
      { coeff := fun i ↦ ghostInvolute (g.coeff i)
        finite_deg := fun k ↦ (g.finite_deg k).subset fun i hi ↦
          ⟨fun h0 ↦ hi.1 (by simp [h0]), hi.2⟩ }
    have hmin_f : min (minDeg f) 0 ≤ minDeg f' := by
      apply minDeg_ge_of_forall (min_le_right _ 0)
      intro i hi
      exact (min_le_left _ 0).trans (minDeg_le fun h0 ↦ hi (by simp [f', h0]))
    have hmin_g : min (minDeg g) 0 ≤ minDeg g' := by
      apply minDeg_ge_of_forall (min_le_right _ 0)
      intro i hi
      exact (min_le_left _ 0).trans (minDeg_le fun h0 ↦ hi (by simp [g', h0]))
    let df := bosonDeg idx - min (minDeg g) (minDeg g')
    let dg := bosonDeg idx - min (minDeg f) (minDeg f')
    change ghostInvolute ((f * g).coeff idx) = (f' * g').coeff idx
    rw [mul_coeff_eq_sum_of_bounds f g idx (df := df) (dg := dg) (by omega) (by omega),
      mul_coeff_eq_sum_of_bounds f' g' idx (df := df) (dg := dg) (by omega) (by omega), map_sum]
    refine Finset.sum_nbij' (fun p ↦ p) (fun p ↦ p) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp ⊢
      have hf1 : f'.coeff p.1 ≠ 0 := by
        intro h0
        apply hp.1.1.1
        have hinv := congrArg ghostInvolute h0
        simpa [f', ghostInvolute_def] using hinv
      have hg1 : g'.coeff p.2 ≠ 0 := by
        intro h0
        apply hp.1.2.1
        have hinv := congrArg ghostInvolute h0
        simpa [g', ghostInvolute_def] using hinv
      exact ⟨⟨⟨hf1, hp.1.1.2⟩, ⟨hg1, hp.1.2.2⟩⟩, hp.2⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp ⊢
      exact ⟨⟨⟨fun h0 ↦ hp.1.1.1 (by simp [f', h0]), hp.1.1.2⟩,
        ⟨fun h0 ↦ hp.1.2.1 (by simp [g', h0]), hp.1.2.2⟩⟩, hp.2⟩
    · intro p _
      exact map_mul ghostInvolute _ _
  map_zero' := by ext idx; simp
  map_add' f g := by ext idx; simp [map_add]
  commutes' r := by
    ext idx
    by_cases h : idx = (0, 0)
    · subst h; simp [algebraMap_eq_ofCoeff, ofCoeff_def]
    · simp [algebraMap_eq_ofCoeff, ofCoeff_coeff_of_ne h]

@[simp]
theorem seriesInvolute_coeff (f : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (seriesInvolute f).coeff idx = ghostInvolute (f.coeff idx) := by rfl

@[simp]
theorem seriesInvolute_seriesInvolute (f : FormalBRSTSeries A n m) :
    seriesInvolute (seriesInvolute f) = f := by
  ext idx
  simp [ghostInvolute_def]

theorem seriesInvolute_eq_self_of_mem_paritySubmodule_zero {f : FormalBRSTSeries A n m}
    (hf : f ∈ paritySubmodule 0) :
    seriesInvolute f = f := by
  ext idx
  exact ghostInvolute_eq_self_of_mem_parity_zero (mem_paritySubmodule_iff.mp hf idx)

theorem seriesInvolute_eq_neg_of_mem_paritySubmodule_one {f : FormalBRSTSeries A n m}
    (hf : f ∈ paritySubmodule 1) :
    seriesInvolute f = -f := by
  ext idx
  exact ghostInvolute_eq_neg_of_mem_parity_one (mem_paritySubmodule_iff.mp hf idx)

/-- Moving an odd formal series `v ∈ paritySubmodule 1` past any `f` applies `seriesInvolute`. -/
theorem odd_mul_eq_seriesInvolute_mul {v : FormalBRSTSeries A n m} (hv : v ∈ paritySubmodule 1)
    (f : FormalBRSTSeries A n m) :
    v * f = seriesInvolute f * v := by
  let f₀ := Superalgebra.proj (paritySubmodule (A := A) (n := n) (m := m)) 0 f
  let f₁ := Superalgebra.proj (paritySubmodule (A := A) (n := n) (m := m)) 1 f
  have hf₀ : f₀ ∈ paritySubmodule 0 :=
    Superalgebra.proj_mem (paritySubmodule (A := A) (n := n) (m := m)) 0 f
  have hf₁ : f₁ ∈ paritySubmodule 1 :=
    Superalgebra.proj_mem (paritySubmodule (A := A) (n := n) (m := m)) 1 f
  have hdecomp : f = f₀ + f₁ :=
    (Superalgebra.proj_zero_add_proj_one (paritySubmodule (A := A) (n := n) (m := m)) f).symm
  have h0 : v * f₀ = seriesInvolute f₀ * v := by
    rw [seriesInvolute_eq_self_of_mem_paritySubmodule_zero hf₀]
    exact (commute_of_mem_paritySubmodule_zero hf₀ v).symm.eq
  have h1 : v * f₁ = seriesInvolute f₁ * v := by
    rw [seriesInvolute_eq_neg_of_mem_paritySubmodule_one hf₁, neg_mul]
    exact anticommute_of_mem_paritySubmodule_one hv hf₁
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [mul_add, map_add, add_mul, h0, h1]

/-- Coefficientwise lift of a ghost $A$-linear operator `φ` to `FormalBRSTSeries A n m`. -/
noncomputable def liftGhostLinear (φ : GhostAlgebra A m →ₗ[A] GhostAlgebra A m) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m where
  toFun f :=
    { coeff := fun idx ↦ φ (f.coeff idx)
      finite_deg := fun k ↦ (f.finite_deg k).subset fun idx hidx ↦
        ⟨fun hf0 ↦ hidx.1 (by simp [hf0]), hidx.2⟩ }
  map_add' f g := by ext idx; simp [map_add]
  map_smul' r f := by ext idx; simp [map_smul]

@[simp]
theorem liftGhostLinear_coeff (φ : GhostAlgebra A m →ₗ[A] GhostAlgebra A m)
    (f : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (liftGhostLinear φ f).coeff idx = φ (f.coeff idx) := by rfl

theorem liftGhostLinear_mem_filtrationSubmodule (φ : GhostAlgebra A m →ₗ[A] GhostAlgebra A m)
    {l : ℤ} {f : FormalBRSTSeries A n m} (hf : f ∈ filtrationSubmodule l) :
    liftGhostLinear φ f ∈ filtrationSubmodule l := by
  rw [mem_filtrationSubmodule_iff]
  intro idx hne
  exact mem_filtrationSubmodule_iff.mp hf idx fun h0 ↦ hne (by simp [h0])

@[simp]
theorem liftGhostLinear_ofGhost (φ : GhostAlgebra A m →ₗ[A] GhostAlgebra A m)
    (u : GhostAlgebra A m) :
    (liftGhostLinear φ (ofGhost u : FormalBRSTSeries A n m)) = ofGhost (φ u) := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [ofGhost_def]
  · simp [ofGhost_def, monomial_coeff_of_ne h]

private theorem min_minDeg_le_minDeg_liftGhostLinear
    (φ : GhostAlgebra A m →ₗ[A] GhostAlgebra A m) (f : FormalBRSTSeries A n m) :
    min (minDeg f) 0 ≤ minDeg (liftGhostLinear φ f) := by
  apply minDeg_ge_of_forall (min_le_right _ 0)
  intro i hi
  exact (min_le_left _ 0).trans (minDeg_le fun h0 ↦ hi (by simp [h0]))

private theorem mul_coeff_eq_sum_superset_brst
    (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m)
    {Sf Sg : Finset (BosonIndex n m)}
    (hSf : ∀ x, f.coeff x ≠ 0 → bosonDeg x ≤ bosonDeg idx - minDeg g → x ∈ Sf)
    (hSg : ∀ y, g.coeff y ≠ 0 → bosonDeg y ≤ bosonDeg idx - minDeg f → y ∈ Sg) :
    (f * g).coeff idx =
      ∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = idx, f.coeff p.1 * g.coeff p.2 := by
  rw [mul_coeff]
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hSf p.1 hp.1.1.1 hp.1.1.2, hSg p.2 hp.1.2.1 hp.1.2.2⟩, hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hp hnot
    by_cases hf0 : f.coeff p.1 = 0
    · simp [hf0]
    · by_cases hg0 : g.coeff p.2 = 0
      · simp [hg0]
      · exfalso
        apply hnot
        have h1 := minDeg_le hf0
        have h2 := minDeg_le hg0
        have hsum : bosonDeg p.1 + bosonDeg p.2 = bosonDeg idx := by
          rw [← bosonDeg_add, hp.2]
        exact ⟨⟨(f.finite_deg _).mem_toFinset.mpr ⟨hf0, by omega⟩,
          (g.finite_deg _).mem_toFinset.mpr ⟨hg0, by omega⟩⟩, hp.2⟩

/-- Coefficientwise lift of $\iota_{\partial / \partial c^a}$ to `FormalBRSTSeries A n m`. -/
noncomputable def liftContractC (a : Fin m) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m :=
  liftGhostLinear (ghostContractC a)

theorem liftContractC_def (a : Fin m) :
    (liftContractC a : FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m) =
      liftGhostLinear (ghostContractC a) := by rfl

/-- Coefficientwise lift of $\iota_{\partial / \partial \bar{c}_a}$ to `FormalBRSTSeries A n m`. -/
noncomputable def liftContractCBar (a : Fin m) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m :=
  liftGhostLinear (ghostContractCBar a)

theorem liftContractCBar_def (a : Fin m) :
    (liftContractCBar a : FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m) =
      liftGhostLinear (ghostContractCBar a) := by rfl

theorem liftContractC_mem_filtrationSubmodule (a : Fin m) {l : ℤ}
    {f : FormalBRSTSeries A n m} (hf : f ∈ filtrationSubmodule l) :
    liftContractC a f ∈ filtrationSubmodule l :=
  liftGhostLinear_mem_filtrationSubmodule (ghostContractC a) hf

theorem liftContractCBar_mem_filtrationSubmodule (a : Fin m) {l : ℤ}
    {f : FormalBRSTSeries A n m} (hf : f ∈ filtrationSubmodule l) :
    liftContractCBar a f ∈ filtrationSubmodule l :=
  liftGhostLinear_mem_filtrationSubmodule (ghostContractCBar a) hf

theorem liftContractC_mul (a : Fin m) (f g : FormalBRSTSeries A n m) :
    liftContractC a (f * g) = liftContractC a f * g + seriesInvolute f * liftContractC a g := by
  ext idx
  have hmin_df := min_minDeg_le_minDeg_liftGhostLinear (ghostContractC a) f
  have hmin_dg := min_minDeg_le_minDeg_liftGhostLinear (ghostContractC a) g
  have hmin_if : min (minDeg f) 0 ≤ minDeg (seriesInvolute f) := by
    apply minDeg_ge_of_forall (min_le_right _ 0)
    intro i hi
    exact (min_le_left _ 0).trans (minDeg_le fun h0 ↦ hi (by simp [h0]))
  let df := bosonDeg idx - min (minDeg g) (minDeg (liftContractC a g))
  let dg := bosonDeg idx -
    min (min (minDeg f) (minDeg (liftContractC a f))) (minDeg (seriesInvolute f))
  have hfg : (f * g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * g.coeff p.2 :=
    mul_coeff_eq_sum_of_bounds f g idx (by omega) (by omega)
  have h1 : (liftContractC a f * g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        ghostContractC a (f.coeff p.1) * g.coeff p.2 :=
    mul_coeff_eq_sum_superset_brst (liftContractC a f) g idx
      (fun x hx hdx ↦ (f.finite_deg df).mem_toFinset.mpr
        ⟨fun h0 ↦ hx (by simp [liftContractC, h0]), by omega⟩)
      (fun y hy hdy ↦ (g.finite_deg dg).mem_toFinset.mpr ⟨hy, by omega⟩)
  have h2 : (seriesInvolute f * liftContractC a g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        ghostInvolute (f.coeff p.1) * ghostContractC a (g.coeff p.2) :=
    mul_coeff_eq_sum_superset_brst (seriesInvolute f) (liftContractC a g) idx
      (fun x hx hdx ↦ (f.finite_deg df).mem_toFinset.mpr
        ⟨fun h0 ↦ hx (by simp [h0]), by omega⟩)
      (fun y hy hdy ↦ (g.finite_deg dg).mem_toFinset.mpr
        ⟨fun h0 ↦ hy (by simp [liftContractC, h0]), by omega⟩)
  rw [add_coeff, h1, h2, liftContractC, liftGhostLinear_coeff, hfg, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ghostContractC_mul a _ _

theorem liftContractCBar_mul (a : Fin m) (f g : FormalBRSTSeries A n m) :
    liftContractCBar a (f * g) =
      liftContractCBar a f * g + seriesInvolute f * liftContractCBar a g := by
  ext idx
  have hmin_df := min_minDeg_le_minDeg_liftGhostLinear (ghostContractCBar a) f
  have hmin_dg := min_minDeg_le_minDeg_liftGhostLinear (ghostContractCBar a) g
  have hmin_if : min (minDeg f) 0 ≤ minDeg (seriesInvolute f) := by
    apply minDeg_ge_of_forall (min_le_right _ 0)
    intro i hi
    exact (min_le_left _ 0).trans (minDeg_le fun h0 ↦ hi (by simp [h0]))
  let df := bosonDeg idx - min (minDeg g) (minDeg (liftContractCBar a g))
  let dg := bosonDeg idx -
    min (min (minDeg f) (minDeg (liftContractCBar a f))) (minDeg (seriesInvolute f))
  have hfg : (f * g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * g.coeff p.2 :=
    mul_coeff_eq_sum_of_bounds f g idx (by omega) (by omega)
  have h1 : (liftContractCBar a f * g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        ghostContractCBar a (f.coeff p.1) * g.coeff p.2 :=
    mul_coeff_eq_sum_superset_brst (liftContractCBar a f) g idx
      (fun x hx hdx ↦ (f.finite_deg df).mem_toFinset.mpr
        ⟨fun h0 ↦ hx (by simp [liftContractCBar, h0]), by omega⟩)
      (fun y hy hdy ↦ (g.finite_deg dg).mem_toFinset.mpr ⟨hy, by omega⟩)
  have h2 : (seriesInvolute f * liftContractCBar a g).coeff idx =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        ghostInvolute (f.coeff p.1) * ghostContractCBar a (g.coeff p.2) :=
    mul_coeff_eq_sum_superset_brst (seriesInvolute f) (liftContractCBar a g) idx
      (fun x hx hdx ↦ (f.finite_deg df).mem_toFinset.mpr
        ⟨fun h0 ↦ hx (by simp [h0]), by omega⟩)
      (fun y hy hdy ↦ (g.finite_deg dg).mem_toFinset.mpr
        ⟨fun h0 ↦ hy (by simp [liftContractCBar, h0]), by omega⟩)
  rw [add_coeff, h1, h2, liftContractCBar, liftGhostLinear_coeff, hfg, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ghostContractCBar_mul a _ _

theorem liftContractC_eq_zero_of_isPureBosonic (a : Fin m) {g : FormalBRSTSeries A n m}
    (hg : IsPureBosonic g) :
    liftContractC a g = 0 := by
  ext idx
  obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hg idx
  simp [liftContractC, ← hc]

theorem liftContractCBar_eq_zero_of_isPureBosonic (a : Fin m) {g : FormalBRSTSeries A n m}
    (hg : IsPureBosonic g) :
    liftContractCBar a g = 0 := by
  ext idx
  obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hg idx
  simp [liftContractCBar, ← hc]

@[simp]
theorem liftContractC_varC (a b : Fin m) :
    liftContractC a (varC b : FormalBRSTSeries A n m) = if b = a then 1 else 0 := by
  rw [varC_def, liftContractC, liftGhostLinear_ofGhost, ghostContractC_ghostC]
  split_ifs <;> simp [ofGhost_def, one_def]

@[simp]
theorem liftContractC_varCBar (a b : Fin m) :
    liftContractC a (varCBar b : FormalBRSTSeries A n m) = 0 := by
  rw [varCBar_def, liftContractC, liftGhostLinear_ofGhost, ghostContractC_ghostCBar]
  simp [ofGhost_def]

@[simp]
theorem liftContractCBar_varC (a b : Fin m) :
    liftContractCBar a (varC b : FormalBRSTSeries A n m) = 0 := by
  rw [varC_def, liftContractCBar, liftGhostLinear_ofGhost, ghostContractCBar_ghostC]
  simp [ofGhost_def]

@[simp]
theorem liftContractCBar_varCBar (a b : Fin m) :
    liftContractCBar a (varCBar b : FormalBRSTSeries A n m) = if b = a then 1 else 0 := by
  rw [varCBar_def, liftContractCBar, liftGhostLinear_ofGhost, ghostContractCBar_ghostCBar]
  split_ifs <;> simp [ofGhost_def, one_def]

theorem liftContractCBar_anticomm (a b : Fin m) (f : FormalBRSTSeries A n m) :
    liftContractCBar a (liftContractCBar b f) +
      liftContractCBar b (liftContractCBar a f) = 0 := by
  ext idx
  simp only [add_coeff, zero_coeff, liftContractCBar, liftGhostLinear_coeff]
  exact ghostContractCBar_anticomm a b (f.coeff idx)

/-- General exponential chain rule $L(\exp(\theta)) = \exp(\theta) L(\theta)$ for any
filtration-bounded $A$-linear odd derivation $L$ and any even $\theta \in F_1 \cap R_0$. -/
theorem oddDeriv_expSeries [Algebra ℚ A]
    (L : FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m) (s : ℤ)
    (hfilt : ∀ (l : ℤ) {r : FormalBRSTSeries A n m},
      r ∈ filtrationSubmodule l → L r ∈ filtrationSubmodule (l - s))
    (hleib : ∀ α β : FormalBRSTSeries A n m, L (α * β) = L α * β + seriesInvolute α * L β)
    {θ : FormalBRSTSeries A n m} (hθ : θ ∈ filtrationSubmodule 1)
    (heven : θ ∈ paritySubmodule 0) :
    L (expSeries θ) = expSeries θ * L θ := by
  have hL1 : L 1 = 0 := by
    have h11 := hleib 1 1
    rw [mul_one, mul_one, map_one seriesInvolute, one_mul] at h11
    exact left_eq_add.mp h11
  have hcomm : Commute θ (L θ) := commute_of_mem_paritySubmodule_zero heven (L θ)
  have hpow_even : ∀ i : ℕ, θ ^ i ∈ paritySubmodule 0 := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact one_mem_paritySubmodule_zero
    | succ i ih => rw [pow_succ]; simpa using mul_mem_paritySubmodule ih heven
  have hLpow : ∀ i : ℕ, L (θ ^ (i + 1)) = (i + 1) • (θ ^ i * L θ) := by
    intro i
    induction i with
    | zero =>
      rw [zero_add, pow_one, pow_zero, one_nsmul, one_mul]
    | succ i ih =>
      rw [pow_succ θ (i + 1), hleib, ih,
        seriesInvolute_eq_self_of_mem_paritySubmodule_zero (hpow_even (i + 1))]
      have hmul_smul : ((i + 1) • (θ ^ i * L θ)) * θ = (i + 1) • (θ ^ (i + 1) * L θ) := by
        rw [← Nat.cast_smul_eq_nsmul A, smul_mul_assoc, Nat.cast_smul_eq_nsmul,
          mul_assoc, hcomm.symm.eq, ← mul_assoc, ← pow_succ]
      calc ((i + 1) • (θ ^ i * L θ)) * θ + θ ^ (i + 1) * L θ
          = (i + 1) • (θ ^ (i + 1) * L θ) + 1 • (θ ^ (i + 1) * L θ) := by
              rw [hmul_smul, one_nsmul]
        _ = (i + 1 + 1) • (θ ^ (i + 1) * L θ) := (add_nsmul _ _ _).symm
  ext idx
  let b1 : ℤ := bosonDeg idx + max 0 s + 2
  let b2 : ℤ := bosonDeg idx - min 0 (minDeg (L θ)) + 2
  let M : ℕ := (max 1 (max b1 b2)).toNat
  have hM_pos : 0 < M := by omega
  have hMs : bosonDeg idx < (M : ℤ) + 1 - s := by omega
  have hMm : bosonDeg idx < (M : ℤ) + minDeg (L θ) := by omega
  let P : ℕ → FormalBRSTSeries A n m := fun K ↦
    ∑ i ∈ Finset.range K, ((i.factorial : ℚ)⁻¹) • (θ ^ i)
  have hrem_mem : ∀ K : ℕ, 0 < K → expSeries θ - P K ∈ filtrationSubmodule (K : ℤ) := by
    intro K hKpos
    rw [mem_filtrationSubmodule_iff]
    intro j hj
    by_contra hlt
    push Not at hlt
    apply hj
    rw [sub_coeff, expSeries_coeff_of_mem_filtrationSubmodule_one (A := A) hθ j hlt hKpos]
    simp [P, sum_coeff, smul_coeff]
  have hLP_eq : (L (expSeries θ)).coeff idx = (L (P (M + 1))).coeff idx := by
    have hsub : L (expSeries θ) - L (P (M + 1)) = L (expSeries θ - P (M + 1)) :=
      (map_sub L _ _).symm
    have hmem : L (expSeries θ - P (M + 1)) ∈ filtrationSubmodule (((M + 1 : ℕ) : ℤ) - s) :=
      hfilt ((M + 1 : ℕ) : ℤ) (hrem_mem (M + 1) (Nat.succ_pos M))
    have h0 : (L (expSeries θ - P (M + 1))).coeff idx = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hmem idx hne
      omega
    have hdiff := congrArg (fun r ↦ r.coeff idx) hsub
    rw [sub_coeff, h0] at hdiff
    exact sub_eq_zero.mp hdiff
  have hLP_eval : L (P (M + 1)) = P M * L θ := by
    dsimp only [P]
    rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, hL1, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq1 : L ((((i + 1).factorial : ℚ)⁻¹) • (θ ^ (i + 1))) =
        (((i + 1).factorial : ℚ)⁻¹) • L (θ ^ (i + 1)) := by
      rw [← IsScalarTower.algebraMap_smul A, LinearMap.map_smul, IsScalarTower.algebraMap_smul]
    rw [hq1, hLpow i, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_assoc]
    congr 1
    have hfac : ((i + 1).factorial : ℚ) = ((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ i
    have hne1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hne2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [hfac]
    field_simp
  have hmul_eq : (P M * L θ).coeff idx = (expSeries θ * L θ).coeff idx := by
    have hdiff_mem : (expSeries θ - P M) * L θ ∈ filtrationSubmodule ((M : ℤ) + minDeg (L θ)) :=
      mul_mem_filtrationSubmodule (hrem_mem M hM_pos) (self_mem_filtrationSubmodule_minDeg (L θ))
    have h0 : ((expSeries θ - P M) * L θ).coeff idx = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hdiff_mem idx hne
      omega
    have hsub : expSeries θ * L θ - P M * L θ = (expSeries θ - P M) * L θ := (sub_mul _ _ _).symm
    have hdiff := congrArg (fun r ↦ r.coeff idx) hsub
    rw [sub_coeff, h0] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  rw [hLP_eq, hLP_eval, hmul_eq]

end SeriesContractionLifts

end Papers.arxiv_2609_05872
