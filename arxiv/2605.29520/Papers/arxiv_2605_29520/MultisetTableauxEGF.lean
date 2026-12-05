module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multiset Young Tableaux and Entire Exponential Generating Functions

Formalizes multiset Young tableaux on finite diagrams $D \subseteq \mathbb{Z}^2$ and their
exponential generating functions from Section 2.2 of Lorenzo Vito Dal Zovo, *On certain
combinatorial expressions of TASEP transition probabilities* (`arXiv:2605.29520v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsOrderCompatibleLabeling`: order-compatible surjective labelings $\ell : \mathrm{Fin}\, n \to P$
  of a poset $P$, with `isOrderCompatibleLabeling_iff_not_gt`,
  `isOrderCompatibleLabeling_iff_precedes`, and `instDecidableIsOrderCompatibleLabeling`.
- `MultisetTableau`, `multisetTableauCount`: $F(D, n)$ and $f^D(n) = |F(D, n)|$ on diagrams
  $D \subseteq \mathbb{Z}^2$, order and order-dual invariance, extremal cells, $f^D(|D|) = e(D)$,
  $f^D(n) = 0 \iff n < |D|$ for $D \ne \emptyset$, and $f^D(n) \le |D|^n$.
- `diagramEGF`, `diagramComplexEGF`: $\mathcal{F}^D(t) = \sum_{n = 0}^{\infty} f^D(n) t^n / n!$ on
  $\mathbb{R}$ and $\mathbb{C}$, exponential bounds, Cauchy–Hadamard root limit, and entireness
  (`analyticOnNhd_diagramComplexEGF`, `differentiable_diagramComplexEGF`).

## Source correspondence

From `main.tex` (`arXiv:2605.29520v1`, Section 2.2):
- Labelings $F(D, n)$ (Eq. (4)): `IsOrderCompatibleLabeling`, `MultisetTableau`.
- Counts $f^D(n)$ (Eq. (5)): `multisetTableauCount`,
  `isOrderCompatibleLabeling_iff_precedes`, `multisetTableauCardEquivLinearExtension`,
  `multisetTableauCount_card_eq_linearExtensionCount`, `multisetTableauCount_eq_zero_iff`.
- Exponential generating function $\mathcal{F}^D$ and entireness (Eq. (6)): `diagramEGF`,
  `diagramComplexEGF`, `multisetTableauCount_le_card_pow`,
  `tendsto_root_multisetTableauCount_div_factorial`, `diagramComplexEGFSeries_radius`,
  `analyticOnNhd_diagramComplexEGF`, `differentiable_diagramComplexEGF`.
- For the empty-diagram vanishing hypothesis ($D \ne \emptyset$) and the $k^n = |D|^n$ word bound
  used in the Cauchy–Hadamard proof, see `Papers/arxiv_2605_29520/README.md`.
-/

public section

namespace Papers.arxiv_2605_29520

open scoped Nat NNReal Topology

/-- A labeling $\ell : \mathrm{Fin}\, n \to P$ of a poset $P$ is order-compatible if $\ell$ is
surjective and whenever $i < j$, either $\ell(i) \le \ell(j)$ or $\ell(i), \ell(j)$ are
incomparable. -/
def IsOrderCompatibleLabeling {P : Type*} [PartialOrder P] {n : ℕ} (ℓ : Fin n → P) : Prop :=
  Function.Surjective ℓ ∧ ∀ ⦃i j : Fin n⦄, i < j → ℓ i ≤ ℓ j ∨ (¬ ℓ i ≤ ℓ j ∧ ¬ ℓ j ≤ ℓ i)

/-- Definitional unfolding of `IsOrderCompatibleLabeling`. -/
theorem isOrderCompatibleLabeling_def {P : Type*} [PartialOrder P] {n : ℕ} (ℓ : Fin n → P) :
    IsOrderCompatibleLabeling ℓ ↔
      Function.Surjective ℓ ∧
        ∀ ⦃i j : Fin n⦄, i < j → ℓ i ≤ ℓ j ∨ (¬ ℓ i ≤ ℓ j ∧ ¬ ℓ j ≤ ℓ i) := by rfl

/-- Order-compatibility is equivalent to surjectivity and $\neg (\ell(j) < \ell(i))$ for $i < j$. -/
@[simp, grind =]
theorem isOrderCompatibleLabeling_iff_not_gt {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} :
    IsOrderCompatibleLabeling ℓ ↔
      Function.Surjective ℓ ∧ ∀ ⦃i j : Fin n⦄, i < j → ¬ (ℓ j < ℓ i) := by
  rw [isOrderCompatibleLabeling_def]
  refine and_congr_right' (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ⟨fun h hlt ↦ ?_, ?_⟩)
  · exact h.elim (fun hle ↦ not_lt_of_ge hle hlt) fun ⟨_, hnle⟩ ↦ hnle hlt.le
  · intro h; by_cases hle : ℓ i ≤ ℓ j
    · exact Or.inl hle
    · exact Or.inr ⟨hle, fun hge ↦ h (lt_of_le_of_ne hge fun heq ↦ hle heq.ge)⟩

/-- Strict-precedence characterization: $\ell$ is order-compatible iff $\ell$ is surjective and for
every $c < d$ in $P$, every occurrence of $c$ precedes every occurrence of $d$. -/
theorem isOrderCompatibleLabeling_iff_precedes {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} :
    IsOrderCompatibleLabeling ℓ ↔
      Function.Surjective ℓ ∧ ∀ ⦃c d : P⦄, c < d → ∀ ⦃i j : Fin n⦄, ℓ i = c → ℓ j = d → i < j := by
  rw [isOrderCompatibleLabeling_iff_not_gt]
  refine and_congr_right' ⟨fun h c d hcd i j hi hj ↦ ?_, fun h i j hij hlt ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · exact absurd (hi.symm.trans hj) hcd.ne
    · exact absurd (hj ▸ hi ▸ hcd) (h hji)
  · exact lt_asymm hij (h hlt rfl rfl)

/-- Every order-compatible labeling $\ell : \mathrm{Fin}\, n \to P$ is surjective. -/
theorem IsOrderCompatibleLabeling.surjective {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} (hℓ : IsOrderCompatibleLabeling ℓ) : Function.Surjective ℓ :=
  (isOrderCompatibleLabeling_iff_not_gt.mp hℓ).1

/-- In an order-compatible labeling $\ell$, $i < j$ implies $\neg (\ell(j) < \ell(i))$. -/
theorem IsOrderCompatibleLabeling.not_gt {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} (hℓ : IsOrderCompatibleLabeling ℓ) {i j : Fin n} (hij : i < j) :
    ¬ (ℓ j < ℓ i) :=
  (isOrderCompatibleLabeling_iff_not_gt.mp hℓ).2 hij

/-- In an order-compatible labeling $\ell$, $\ell(i) < \ell(j)$ forces $i < j$. -/
theorem IsOrderCompatibleLabeling.lt_of_lt {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} (hℓ : IsOrderCompatibleLabeling ℓ) {i j : Fin n} (h : ℓ i < ℓ j) : i < j :=
  (isOrderCompatibleLabeling_iff_precedes.mp hℓ).2 h rfl rfl

/-- For $0 < n$, every order-compatible labeling maps $n - 1$ to a maximal element of $P$. -/
theorem IsOrderCompatibleLabeling.isMax_apply_last {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} (hℓ : IsOrderCompatibleLabeling ℓ) (hn : 0 < n) :
    IsMax (ℓ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := fun d hd ↦ by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact le_rfl
  · obtain ⟨i, rfl⟩ := hℓ.surjective d
    have hi : n - 1 < (i : ℕ) := Fin.lt_def.mp (hℓ.lt_of_lt hlt)
    have hilt := i.isLt; omega

/-- For $0 < n$, every order-compatible labeling maps $0$ to a minimal element of $P$. -/
theorem IsOrderCompatibleLabeling.isMin_apply_zero {P : Type*} [PartialOrder P] {n : ℕ}
    {ℓ : Fin n → P} (hℓ : IsOrderCompatibleLabeling ℓ) (hn : 0 < n) : IsMin (ℓ ⟨0, hn⟩) :=
  fun c hc ↦ (eq_or_lt_of_le hc).elim (fun h ↦ h.ge) fun hlt ↦ by
    obtain ⟨i, rfl⟩ := hℓ.surjective c
    exact (Nat.not_lt_zero i.1 (Fin.lt_def.mp (hℓ.lt_of_lt hlt))).elim

/-- Decidability of `IsOrderCompatibleLabeling` on finite partially ordered sets. -/
instance instDecidableIsOrderCompatibleLabeling {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] {n : ℕ} (ℓ : Fin n → P) : Decidable (IsOrderCompatibleLabeling ℓ) :=
  let _ : DecidableEq P := decidableEqOfDecidableLE
  let _ : DecidableLT P := decidableLTOfDecidableLE
  decidable_of_iff ((∀ c : P, ∃ i : Fin n, ℓ i = c) ∧ ∀ i j : Fin n, i < j → ¬ (ℓ j < ℓ i))
    isOrderCompatibleLabeling_iff_not_gt.symm

/-- The type $F(D, n)$ of order-compatible surjective labelings $\ell : \mathrm{Fin}\, n \to D$ of a
finite diagram $D \subseteq \mathbb{Z}^2$ under the coordinatewise partial order. -/
abbrev MultisetTableau (D : Finset (ℤ × ℤ)) (n : ℕ) : Type :=
  {ℓ : Fin n → ↥D // IsOrderCompatibleLabeling ℓ}

/-- The count $f^D(n) = |F(D, n)|$ of order-compatible surjective labelings of length $n$ on $D$. -/
def multisetTableauCount (D : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  Fintype.card (MultisetTableau D n)

/-- Definitional unfolding of `multisetTableauCount`. -/
theorem multisetTableauCount_def (D : Finset (ℤ × ℤ)) (n : ℕ) :
    multisetTableauCount D n = Fintype.card (MultisetTableau D n) := by rfl

/-- `multisetTableauCount D n` agrees with `Nat.card (MultisetTableau D n)`. -/
theorem multisetTableauCount_eq_natCard (D : Finset (ℤ × ℤ)) (n : ℕ) :
    multisetTableauCount D n = Nat.card (MultisetTableau D n) := by
  rw [multisetTableauCount_def, Nat.card_eq_fintype_card]

/-- For $0 < n$ and $\ell \in F(D, n)$, the terminal cell $\ell(n - 1)$ is maximal in $D$. -/
theorem isMax_apply_last_of_multisetTableau {D : Finset (ℤ × ℤ)} {n : ℕ} (hn : 0 < n)
    (ℓ : MultisetTableau D n) : IsMax (ℓ.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :=
  ℓ.2.isMax_apply_last hn

/-- For $0 < n$ and $\ell \in F(D, n)$, the initial cell $\ell(0)$ is minimal in $D$. -/
theorem isMin_apply_zero_of_multisetTableau {D : Finset (ℤ × ℤ)} {n : ℕ} (hn : 0 < n)
    (ℓ : MultisetTableau D n) : IsMin (ℓ.1 ⟨0, hn⟩) :=
  ℓ.2.isMin_apply_zero hn

/-- An order isomorphism $e : D_1 \simeq_{\mathrm{o}} D_2$ induces $F(D_1, n) \simeq F(D_2, n)$. -/
def multisetTableauEquivOfOrderIso {D₁ D₂ : Finset (ℤ × ℤ)} (e : ↥D₁ ≃o ↥D₂) (n : ℕ) :
    MultisetTableau D₁ n ≃ MultisetTableau D₂ n where
  toFun ℓ := ⟨e ∘ ℓ.1, isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨e.surjective.comp ℓ.2.surjective, fun _ _ hij hlt ↦ ℓ.2.not_gt hij (e.lt_iff_lt.mp hlt)⟩⟩
  invFun ℓ := ⟨e.symm ∘ ℓ.1, isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨e.symm.surjective.comp ℓ.2.surjective,
      fun _ _ hij hlt ↦ ℓ.2.not_gt hij (e.symm.lt_iff_lt.mp hlt)⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)

/-- Evaluation of `multisetTableauEquivOfOrderIso` at $i \in \mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem coe_multisetTableauEquivOfOrderIso_apply {D₁ D₂ : Finset (ℤ × ℤ)} (e : ↥D₁ ≃o ↥D₂)
    (n : ℕ) (ℓ : MultisetTableau D₁ n) (i : Fin n) :
    (multisetTableauEquivOfOrderIso e n ℓ).1 i = e (ℓ.1 i) := by rfl

/-- Evaluation of `(multisetTableauEquivOfOrderIso e n).symm` at $i \in \mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem coe_multisetTableauEquivOfOrderIso_symm_apply {D₁ D₂ : Finset (ℤ × ℤ)} (e : ↥D₁ ≃o ↥D₂)
    (n : ℕ) (ℓ : MultisetTableau D₂ n) (i : Fin n) :
    ((multisetTableauEquivOfOrderIso e n).symm ℓ).1 i = e.symm (ℓ.1 i) := by rfl

/-- Order-isomorphic diagrams satisfy $f^{D_1}(n) = f^{D_2}(n)$ for all $n$. -/
theorem multisetTableauCount_eq_of_orderIso {D₁ D₂ : Finset (ℤ × ℤ)} (e : ↥D₁ ≃o ↥D₂) (n : ℕ) :
    multisetTableauCount D₁ n = multisetTableauCount D₂ n := by
  rw [multisetTableauCount_def, multisetTableauCount_def]
  exact Fintype.card_congr (multisetTableauEquivOfOrderIso e n)

/-- An order isomorphism $e : D_1 \simeq_{\mathrm{o}} D_2^{\mathrm{op}}$ induces
$F(D_1, n) \simeq F(D_2, n)$ by reversing indices via `Fin.rev`. -/
def multisetTableauEquivOfOrderDualIso {D₁ D₂ : Finset (ℤ × ℤ)} (e : ↥D₁ ≃o (↥D₂)ᵒᵈ) (n : ℕ) :
    MultisetTableau D₁ n ≃ MultisetTableau D₂ n where
  toFun ℓ := ⟨fun i ↦ OrderDual.ofDual (e (ℓ.1 i.rev)), isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨fun y ↦ let ⟨k, hk⟩ := ℓ.2.surjective (e.symm (OrderDual.toDual y)); ⟨k.rev, by simp [hk]⟩,
      fun _ _ hij hlt ↦ ℓ.2.not_gt (Fin.rev_lt_rev.mpr hij)
        (e.lt_iff_lt.mp (show e (ℓ.1 _) < e (ℓ.1 _) from hlt))⟩⟩
  invFun ℓ := ⟨fun i ↦ e.symm (OrderDual.toDual (ℓ.1 i.rev)),
    isOrderCompatibleLabeling_iff_not_gt.mpr
      ⟨fun x ↦ let ⟨k, hk⟩ := ℓ.2.surjective (OrderDual.ofDual (e x)); ⟨k.rev, by simp [hk]⟩,
        fun i j hij hlt ↦ by
          have hlt_dual : OrderDual.toDual (ℓ.1 j.rev) < OrderDual.toDual (ℓ.1 i.rev) :=
            e.symm.lt_iff_lt.mp hlt
          exact ℓ.2.not_gt (Fin.rev_lt_rev.mpr hij) hlt_dual⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)

/-- Evaluation of `multisetTableauEquivOfOrderDualIso` at $i \in \mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem coe_multisetTableauEquivOfOrderDualIso_apply {D₁ D₂ : Finset (ℤ × ℤ)}
    (e : ↥D₁ ≃o (↥D₂)ᵒᵈ) (n : ℕ) (ℓ : MultisetTableau D₁ n) (i : Fin n) :
    (multisetTableauEquivOfOrderDualIso e n ℓ).1 i = OrderDual.ofDual (e (ℓ.1 i.rev)) := by rfl

/-- Evaluation of `(multisetTableauEquivOfOrderDualIso e n).symm` at $i \in \mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem coe_multisetTableauEquivOfOrderDualIso_symm_apply {D₁ D₂ : Finset (ℤ × ℤ)}
    (e : ↥D₁ ≃o (↥D₂)ᵒᵈ) (n : ℕ) (ℓ : MultisetTableau D₂ n) (i : Fin n) :
    ((multisetTableauEquivOfOrderDualIso e n).symm ℓ).1 i =
      e.symm (OrderDual.toDual (ℓ.1 i.rev)) := by rfl

/-- Order-anti-isomorphic diagrams satisfy $f^{D_1}(n) = f^{D_2}(n)$ for all $n$. -/
theorem multisetTableauCount_eq_of_orderDualIso {D₁ D₂ : Finset (ℤ × ℤ)} (e : ↥D₁ ≃o (↥D₂)ᵒᵈ)
    (n : ℕ) : multisetTableauCount D₁ n = multisetTableauCount D₂ n := by
  rw [multisetTableauCount_def, multisetTableauCount_def]
  exact Fintype.card_congr (multisetTableauEquivOfOrderDualIso e n)

/-- At length $n = |D|$, $F(D, |D|)$ is canonically in bijection with linear extensions of $D$. -/
noncomputable def multisetTableauCardEquivLinearExtension (D : Finset (ℤ × ℤ)) :
    MultisetTableau D D.card ≃ {e : Fin (Fintype.card ↥D) ≃ ↥D // e.IsLinearExtension} where
  toFun ℓ :=
    have hbij : Function.Bijective ℓ.1 := (Fintype.bijective_iff_surjective_and_card ℓ.1).mpr
      ⟨ℓ.2.surjective, by rw [Fintype.card_fin, Fintype.card_coe]⟩
    ⟨(finCongr (Fintype.card_coe D)).trans (Equiv.ofBijective ℓ.1 hbij),
      Equiv.isLinearExtension_iff_lt.mpr fun _ _ hlt ↦
        Fin.lt_def.mpr (Fin.lt_def.mp (ℓ.2.lt_of_lt (show ℓ.1 _ < ℓ.1 _ from hlt)))⟩
  invFun e := ⟨fun i ↦ e.1 (finCongr (Fintype.card_coe D).symm i),
    isOrderCompatibleLabeling_iff_not_gt.mpr
      ⟨e.1.surjective.comp (finCongr (Fintype.card_coe D).symm).surjective,
        fun _ _ hij hlt ↦ lt_asymm hij (Fin.lt_def.mpr (Fin.lt_def.mp (e.2.lt_of_lt hlt)))⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ by simp)

/-- Evaluation of `multisetTableauCardEquivLinearExtension` at $i \in \mathrm{Fin}\, |D|$. -/
@[simp, grind =]
theorem coe_multisetTableauCardEquivLinearExtension_apply (D : Finset (ℤ × ℤ))
    (ℓ : MultisetTableau D D.card) (i : Fin (Fintype.card ↥D)) :
    (multisetTableauCardEquivLinearExtension D ℓ).1 i =
      ℓ.1 (finCongr (Fintype.card_coe D) i) := by rfl

/-- Evaluation of `(multisetTableauCardEquivLinearExtension D).symm` at $i$. -/
@[simp, grind =]
theorem coe_multisetTableauCardEquivLinearExtension_symm_apply (D : Finset (ℤ × ℤ))
    (e : {e : Fin (Fintype.card ↥D) ≃ ↥D // e.IsLinearExtension}) (i : Fin D.card) :
    ((multisetTableauCardEquivLinearExtension D).symm e).1 i =
      e.1 (finCongr (Fintype.card_coe D).symm i) := by rfl

/-- At $n = |D|$, $f^D(|D|)$ equals the linear extension count $e(D)$. -/
@[simp, grind =]
theorem multisetTableauCount_card_eq_linearExtensionCount (D : Finset (ℤ × ℤ)) :
    multisetTableauCount D D.card = Order.linearExtensionCount ↥D := by
  classical
  rw [multisetTableauCount_def, Order.linearExtensionCount_eq_card]
  exact Fintype.card_congr (multisetTableauCardEquivLinearExtension D)

/-- When $n < |D|$, no surjective labeling $\mathrm{Fin}\, n \to D$ exists, so $F(D, n)$ is
empty. -/
theorem isEmpty_multisetTableau_of_lt {D : Finset (ℤ × ℤ)} {n : ℕ} (hn : n < D.card) :
    IsEmpty (MultisetTableau D n) :=
  ⟨fun ℓ ↦ by
    have hle := Fintype.card_le_of_surjective ℓ.1 ℓ.2.surjective
    rw [Fintype.card_coe, Fintype.card_fin] at hle; omega⟩

/-- Whenever $n < |D|$, the multiset tableau count vanishes: $f^D(n) = 0$. -/
theorem multisetTableauCount_eq_zero_of_lt {D : Finset (ℤ × ℤ)} {n : ℕ} (hn : n < D.card) :
    multisetTableauCount D n = 0 := by
  rw [multisetTableauCount_def]
  have : IsEmpty (MultisetTableau D n) := isEmpty_multisetTableau_of_lt hn
  exact Fintype.card_eq_zero

/-- For any nonempty diagram $D$ and $n \ge |D|$, $0 < f^D(n)$. -/
theorem multisetTableauCount_pos_of_le {D : Finset (ℤ × ℤ)} (hD : D.Nonempty) {n : ℕ}
    (hn : D.card ≤ n) : 0 < multisetTableauCount D n := by
  rw [multisetTableauCount_def]
  obtain ⟨e₀, he₀⟩ := Equiv.exists_isLinearExtension ↥D
  let e : Fin D.card ≃ ↥D := (finCongr (Fintype.card_coe D).symm).trans e₀
  let lastIdx : Fin D.card := ⟨D.card - 1, Nat.sub_lt hD.card_pos zero_lt_one⟩
  let idx : Fin n → Fin D.card := fun i ↦ if hi : (i : ℕ) < D.card then ⟨i, hi⟩ else lastIdx
  have hmono : Monotone idx := fun i j hij ↦ by
    dsimp only [idx]; split_ifs with hi hj hj
    · exact Fin.le_def.mpr hij
    · exact Fin.le_def.mpr (Nat.le_sub_one_of_lt hi)
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
    · exact le_rfl
  have hsurj : Function.Surjective idx := fun k ↦
    ⟨⟨k.1, lt_of_lt_of_le k.isLt hn⟩, by simp [idx, k.isLt]⟩
  have : Nonempty (MultisetTableau D n) := ⟨⟨e ∘ idx, isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨e.surjective.comp hsurj, fun _ _ hij hlt ↦ not_lt_of_ge (hmono hij.le)
      (Fin.lt_def.mpr (Fin.lt_def.mp (he₀.lt_of_lt hlt)))⟩⟩⟩
  exact Fintype.card_pos

/-- For any nonempty diagram $D$, $f^D(n) = 0$ if and only if $n < |D|$. -/
theorem multisetTableauCount_eq_zero_iff {D : Finset (ℤ × ℤ)} (hD : D.Nonempty) {n : ℕ} :
    multisetTableauCount D n = 0 ↔ n < D.card :=
  ⟨fun h ↦ by by_contra! hle; exact (multisetTableauCount_pos_of_le hD hle).ne' h,
    multisetTableauCount_eq_zero_of_lt⟩

/-- On the empty diagram $\emptyset$, the unique empty labeling gives $f^\emptyset(0) = 1$. -/
@[simp, grind =]
theorem multisetTableauCount_empty_zero : multisetTableauCount ∅ 0 = 1 := by
  simpa using multisetTableauCount_card_eq_linearExtensionCount ∅

/-- On the empty diagram $\emptyset$, no positive-length labeling exists:
$f^\emptyset(n + 1) = 0$. -/
@[simp, grind =]
theorem multisetTableauCount_empty_succ (n : ℕ) : multisetTableauCount ∅ (n + 1) = 0 := by
  rw [multisetTableauCount_def]
  have : IsEmpty (MultisetTableau ∅ (n + 1)) := ⟨fun ℓ ↦ Finset.notMem_empty _ (ℓ.1 0).2⟩
  exact Fintype.card_eq_zero

/-- At length $0$, $f^D(0) = 1$ if $D = \emptyset$ and $f^D(0) = 0$ otherwise. -/
theorem multisetTableauCount_zero (D : Finset (ℤ × ℤ)) :
    multisetTableauCount D 0 = if D = ∅ then 1 else 0 := by
  split_ifs with hD
  · subst hD; exact multisetTableauCount_empty_zero
  · exact multisetTableauCount_eq_zero_of_lt (Finset.nonempty_iff_ne_empty.mpr hD).card_pos

/-- Empty-diagram boundary witness: $f^\emptyset(1) = 0$ even though $1 \not< |\emptyset| = 0$. -/
theorem errata_empty_multisetTableauCount_one :
    ¬ ((∅ : Finset (ℤ × ℤ)).card > 1) ∧
      multisetTableauCount ∅ 1 = 0 ∧ ¬ (1 < (∅ : Finset (ℤ × ℤ)).card) := by simp

/-- Exponential word upper bound: $f^D(n) \le |D|^n$ for every diagram $D$ and length $n$. -/
theorem multisetTableauCount_le_card_pow (D : Finset (ℤ × ℤ)) (n : ℕ) :
    multisetTableauCount D n ≤ D.card ^ n := by
  rw [multisetTableauCount_def]
  calc
    Fintype.card (MultisetTableau D n) ≤ Fintype.card (Fin n → ↥D) := Fintype.card_subtype_le _
    _ = (Fintype.card ↥D) ^ Fintype.card (Fin n) := Fintype.card_fun
    _ = D.card ^ n := by rw [Fintype.card_coe, Fintype.card_fin]

/-- Two-cell antichain witness: on $D = \{(0, 2), (1, 1)\}$ at $n = 5$,
$f^D(5) = 30 > 25 = 5^{|D|}$. -/
theorem errata_antichain_gt_n_pow_card :
    let D : Finset (ℤ × ℤ) := {(0, 2), (1, 1)}
    multisetTableauCount D 5 = 30 ∧ 5 ^ D.card < multisetTableauCount D 5 := by
  dsimp only
  have hcard : ({(0, 2), (1, 1)} : Finset (ℤ × ℤ)).card = 2 := by decide
  have hcnt : multisetTableauCount {(0, 2), (1, 1)} 5 = 30 := by
    rw [multisetTableauCount_def]; decide
  exact ⟨hcnt, by rw [hcard, hcnt]; norm_num⟩

/-- The real exponential generating function
$\mathcal{F}^D(t) = \sum_{n = 0}^{\infty} f^D(n) \frac{t^n}{n!}$ of $D \subseteq \mathbb{Z}^2$. -/
noncomputable def diagramEGF (D : Finset (ℤ × ℤ)) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ)

/-- Definitional unfolding of `diagramEGF` as a function of $t \in \mathbb{R}$. -/
theorem diagramEGF_def (D : Finset (ℤ × ℤ)) :
    diagramEGF D =
      fun t : ℝ ↦ ∑' n : ℕ, (multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ) := by rfl

/-- Series expansion of `diagramEGF D t`. -/
theorem diagramEGF_eq_tsum (D : Finset (ℤ × ℤ)) (t : ℝ) :
    diagramEGF D t = ∑' n : ℕ, (multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ) := by rfl

/-- The complex exponential generating function
$\mathcal{F}^D(z) = \sum_{n = 0}^{\infty} f^D(n) \frac{z^n}{n!}$ of $D \subseteq \mathbb{Z}^2$. -/
noncomputable def diagramComplexEGF (D : Finset (ℤ × ℤ)) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ)

/-- Definitional unfolding of `diagramComplexEGF` as a function of $z \in \mathbb{C}$. -/
theorem diagramComplexEGF_def (D : Finset (ℤ × ℤ)) :
    diagramComplexEGF D =
      fun z : ℂ ↦ ∑' n : ℕ, (multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ) := by rfl

/-- Series expansion of `diagramComplexEGF D z`. -/
theorem diagramComplexEGF_eq_tsum (D : Finset (ℤ × ℤ)) (z : ℂ) :
    diagramComplexEGF D z =
      ∑' n : ℕ, (multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ) := by rfl

private lemma norm_diagramComplexEGF_term_le (D : Finset (ℤ × ℤ)) (z : ℂ) (n : ℕ) :
    ‖(multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ)‖ ≤
      ((D.card : ℝ) * ‖z‖) ^ n / (n.factorial : ℝ) := by
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow, mul_pow]
  gcongr; exact_mod_cast multisetTableauCount_le_card_pow D n

private lemma norm_diagramEGF_term_le (D : Finset (ℤ × ℤ)) (t : ℝ) (n : ℕ) :
    ‖(multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ)‖ ≤
      ((D.card : ℝ) * |t|) ^ n / (n.factorial : ℝ) := by
  rw [norm_div, norm_mul, Real.norm_natCast, Real.norm_natCast, norm_pow, Real.norm_eq_abs,
    mul_pow]
  gcongr; exact_mod_cast multisetTableauCount_le_card_pow D n

private lemma summable_norm_diagramEGF_term (D : Finset (ℤ × ℤ)) (t : ℝ) :
    Summable (fun n : ℕ ↦ ‖(multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_diagramEGF_term_le D t)
    (Real.summable_pow_div_factorial ((D.card : ℝ) * |t|))

private lemma summable_norm_diagramComplexEGF_term (D : Finset (ℤ × ℤ)) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖(multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_diagramComplexEGF_term_le D z)
    (Real.summable_pow_div_factorial ((D.card : ℝ) * ‖z‖))

/-- Summability of the real exponential generating series of $D$ for every $t \in \mathbb{R}$. -/
theorem summable_diagramEGF_term (D : Finset (ℤ × ℤ)) (t : ℝ) :
    Summable (fun n : ℕ ↦ (multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ)) :=
  (summable_norm_diagramEGF_term D t).of_norm

/-- The series $\sum_{n = 0}^{\infty} f^D(n) \frac{t^n}{n!}$ converges to `diagramEGF D t`. -/
theorem hasSum_diagramEGF (D : Finset (ℤ × ℤ)) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (multisetTableauCount D n : ℝ) * t ^ n / (n.factorial : ℝ))
      (diagramEGF D t) := by
  rw [diagramEGF_eq_tsum]; exact (summable_diagramEGF_term D t).hasSum

/-- Exponential growth bound $|\mathcal{F}^D(t)| \le \exp(|D| \cdot |t|)$ on $\mathbb{R}$. -/
theorem norm_diagramEGF_le_exp (D : Finset (ℤ × ℤ)) (t : ℝ) :
    |diagramEGF D t| ≤ Real.exp ((D.card : ℝ) * |t|) := by
  rw [diagramEGF_eq_tsum, ← Real.norm_eq_abs, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (norm_tsum_le_tsum_norm (summable_norm_diagramEGF_term D t)).trans
    ((summable_norm_diagramEGF_term D t).tsum_le_tsum (norm_diagramEGF_term_le D t)
      (Real.summable_pow_div_factorial ((D.card : ℝ) * |t|)))

/-- Summability of the complex exponential generating series of $D$ for every $z \in \mathbb{C}$. -/
theorem summable_diagramComplexEGF_term (D : Finset (ℤ × ℤ)) (z : ℂ) :
    Summable (fun n : ℕ ↦ (multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ)) :=
  (summable_norm_diagramComplexEGF_term D z).of_norm

/-- The series $\sum_{n = 0}^{\infty} f^D(n) \frac{z^n}{n!}$ converges to
`diagramComplexEGF D z`. -/
theorem hasSum_diagramComplexEGF (D : Finset (ℤ × ℤ)) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (multisetTableauCount D n : ℂ) * z ^ n / (n.factorial : ℂ))
      (diagramComplexEGF D z) := by
  rw [diagramComplexEGF_eq_tsum]; exact (summable_diagramComplexEGF_term D z).hasSum

/-- Complex exponential growth bound $\|\mathcal{F}^D(z)\| \le \exp(|D| \cdot \|z\|)$ on
$\mathbb{C}$. -/
theorem norm_diagramComplexEGF_le_exp (D : Finset (ℤ × ℤ)) (z : ℂ) :
    ‖diagramComplexEGF D z‖ ≤ Real.exp ((D.card : ℝ) * ‖z‖) := by
  rw [diagramComplexEGF_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (norm_tsum_le_tsum_norm (summable_norm_diagramComplexEGF_term D z)).trans
    ((summable_norm_diagramComplexEGF_term D z).tsum_le_tsum (norm_diagramComplexEGF_term_le D z)
      (Real.summable_pow_div_factorial ((D.card : ℝ) * ‖z‖)))

/-- Restricting `diagramComplexEGF D` to $t \in \mathbb{R}$ recovers `diagramEGF D t`. -/
@[simp, grind =]
theorem diagramComplexEGF_ofReal (D : Finset (ℤ × ℤ)) (t : ℝ) :
    diagramComplexEGF D (t : ℂ) = (diagramEGF D t : ℂ) := by
  rw [diagramComplexEGF_eq_tsum, diagramEGF_eq_tsum, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

/-- At $t = 0$, $\mathcal{F}^D(0) = 1$ if $D = \emptyset$ and $\mathcal{F}^D(0) = 0$ otherwise. -/
@[simp, grind =]
theorem diagramEGF_zero (D : Finset (ℤ × ℤ)) :
    diagramEGF D 0 = if D = ∅ then 1 else 0 := by
  rw [diagramEGF_eq_tsum, tsum_eq_single 0]
  · simp [multisetTableauCount_zero]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- For $D = \emptyset$, $\mathcal{F}^\emptyset(t) = 1$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem diagramEGF_empty (t : ℝ) : diagramEGF ∅ t = 1 := by
  rw [diagramEGF_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp

/-- At $z = 0$, $\mathcal{F}^D(0) = 1$ if $D = \emptyset$ and $\mathcal{F}^D(0) = 0$ otherwise. -/
@[simp, grind =]
theorem diagramComplexEGF_zero (D : Finset (ℤ × ℤ)) :
    diagramComplexEGF D 0 = if D = ∅ then 1 else 0 := by
  rw [diagramComplexEGF_eq_tsum, tsum_eq_single 0]
  · simp [multisetTableauCount_zero]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- For $D = \emptyset$, $\mathcal{F}^\emptyset(z) = 1$ for all $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem diagramComplexEGF_empty (z : ℂ) : diagramComplexEGF ∅ z = 1 := by
  rw [diagramComplexEGF_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp

/-- Cauchy–Hadamard root-test limit:
$\lim_{n \to \infty} \left(\frac{f^D(n)}{n!}\right)^{1 / n} = 0$ for every diagram $D$. -/
theorem tendsto_root_multisetTableauCount_div_factorial (D : Finset (ℤ × ℤ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((multisetTableauCount D n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (summable_diagramEGF_term D δ⁻¹).tendsto_atTop_zero
    1 zero_lt_one
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)).ne'
  set a : ℝ := (multisetTableauCount D n : ℝ) / (n.factorial : ℝ)
  have ha_nonneg : 0 ≤ a := by positivity
  have hlt := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hterm_le : a * (δ⁻¹) ^ n ≤ 1 :=
    (div_mul_eq_mul_div (multisetTableauCount D n : ℝ) (n.factorial : ℝ) ((δ⁻¹) ^ n)).symm ▸ hlt.le
  have ha_le : a ≤ δ ^ n := by
    have hid : a = a * (δ⁻¹) ^ n * δ ^ n := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, mul_one]
    exact hid ▸ mul_le_of_le_one_left (pow_nonneg hδ.le n) hterm_le
  have hrpow_le : a ^ ((1 : ℝ) / (n : ℝ)) ≤ δ := calc
    a ^ ((1 : ℝ) / (n : ℝ)) ≤ (δ ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow ha_nonneg ha_le (by positivity)
    _ = δ ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    _ = δ := by rw [mul_one_div_cancel hn_ne, Real.rpow_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg ha_nonneg _)]
  exact lt_of_le_of_lt hrpow_le (half_lt_self hε)

/-- Formal multilinear power series $\sum_{n = 0}^{\infty} \frac{f^D(n)}{n!} z^n$ representing
`diagramComplexEGF D` at the origin. -/
noncomputable def diagramComplexEGFSeries (D : Finset (ℤ × ℤ)) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n : ℕ ↦ (multisetTableauCount D n : ℂ) / (n.factorial : ℂ))

/-- Definitional unfolding of `diagramComplexEGFSeries`. -/
theorem diagramComplexEGFSeries_def (D : Finset (ℤ × ℤ)) :
    diagramComplexEGFSeries D =
      FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ ↦ (multisetTableauCount D n : ℂ) / (n.factorial : ℂ)) := by rfl

/-- The $n$-th scalar coefficient of `diagramComplexEGFSeries D` is $f^D(n) / n!$. -/
@[simp, grind =]
theorem coeff_diagramComplexEGFSeries (D : Finset (ℤ × ℤ)) (n : ℕ) :
    (diagramComplexEGFSeries D).coeff n = (multisetTableauCount D n : ℂ) / (n.factorial : ℂ) := by
  simp [diagramComplexEGFSeries_def]

/-- The formal power series of $\mathcal{F}^D(z)$ has infinite radius of convergence ($\infty$). -/
@[simp, grind =]
theorem diagramComplexEGFSeries_radius (D : Finset (ℤ × ℤ)) :
    (diagramComplexEGFSeries D).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  have hnorm : (fun n : ℕ ↦ ‖diagramComplexEGFSeries D n‖ * (r : ℝ) ^ n) =
      fun n : ℕ ↦ ‖(multisetTableauCount D n : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)‖ := by
    ext n; rw [diagramComplexEGFSeries_def, FormalMultilinearSeries.ofScalars_norm,
      norm_div, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
      div_mul_eq_mul_div]
  exact hnorm ▸ summable_norm_diagramComplexEGF_term D (r : ℂ)

/-- `diagramComplexEGF D` has power series `diagramComplexEGFSeries D` on the ball of radius $\top$
centered at $0$. -/
theorem hasFPowerSeriesOnBall_diagramComplexEGF (D : Finset (ℤ × ℤ)) :
    HasFPowerSeriesOnBall (diagramComplexEGF D) (diagramComplexEGFSeries D) 0 ⊤ := by
  have hball := (diagramComplexEGFSeries D).hasFPowerSeriesOnBall
    (by rw [diagramComplexEGFSeries_radius]; exact ENNReal.zero_lt_top)
  rw [diagramComplexEGFSeries_radius] at hball
  have hsum : (diagramComplexEGFSeries D).sum = diagramComplexEGF D := by
    ext z; rw [diagramComplexEGFSeries_def]
    change FormalMultilinearSeries.ofScalarsSum
      (fun n : ℕ ↦ (multisetTableauCount D n : ℂ) / (n.factorial : ℂ)) z = diagramComplexEGF D z
    rw [FormalMultilinearSeries.ofScalars_sum_eq, diagramComplexEGF_eq_tsum]
    exact tsum_congr fun n ↦ by rw [smul_eq_mul, div_mul_eq_mul_div]
  rwa [hsum] at hball

/-- For every finite diagram $D \subseteq \mathbb{Z}^2$, $\mathcal{F}^D(z)$ is analytic on
$\mathbb{C}$. -/
theorem analyticOnNhd_diagramComplexEGF (D : Finset (ℤ × ℤ)) :
    AnalyticOnNhd ℂ (diagramComplexEGF D) Set.univ := by
  have h := (hasFPowerSeriesOnBall_diagramComplexEGF D).analyticOnNhd
  rwa [Metric.eball_top] at h

/-- For every finite diagram $D \subseteq \mathbb{Z}^2$, $\mathcal{F}^D(z)$ is entire (complex
differentiable everywhere on $\mathbb{C}$). -/
theorem differentiable_diagramComplexEGF (D : Finset (ℤ × ℤ)) :
    Differentiable ℂ (diagramComplexEGF D) :=
  differentiableOn_univ.mp (analyticOnNhd_diagramComplexEGF D).differentiableOn

end Papers.arxiv_2605_29520
