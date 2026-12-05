module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Finite
   $\mathbf{BM}$-algebras and fixed-point combinators", arXiv:2610.37108,
   https://arxiv.org/abs/2610.37108v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2610_37108.TraceInvariant
import Mathlib.ModelTheory.Satisfiability

/-!
# Infinite $\mathbf{BMI}$-Algebras Without $\mathbf{Y}$-Elements

This module completes Section 2 (and the corresponding negative syntactic and algebraic results from
the Introduction) of Takuma Imamura, *Finite $\mathbf{BM}$--algebras and fixed-point combinators*:

1. **Syntactic trace separation and absence of periodic-point / fixed-point combinators**:
   We define $x$-freeness `CombinatoryLogic.BMITerm.IsFreeOf` and prove that for every $r \ge 1$ and
   every $x$-free term $Y \in \mathcal{T}_{\mathbf{BMI}}(V)$, the $x$-trace invariant separates
   $Y x$ from $x^r (Y x)$ (`CombinatoryLogic.traceInv_mul_var_ne_iterMulLeft`). By
   $=_w$-invariance of `traceInv`, no $x$-free $\mathbf{BMI}$-term satisfies $Y x =_w x^r (Y x)$
   (`CombinatoryLogic.not_weakEq_iterMulLeft_of_isFreeOf`), resolving Smullyan's fixed-point
   combinator problem negatively in both the $\mathbf{BMI}$- and $\mathbf{BM}$-fragments
   (`CombinatoryLogic.not_exists_closed_bmi_fpc_of_var`,
   `CombinatoryLogic.not_exists_closed_bmi_fpc`,
   `CombinatoryLogic.not_exists_closed_bm_fpc`), while exhibiting explicit non-$x$-free witnesses
   (`CombinatoryLogic.weakRed_and_traceInv_eq_nonFreeTerm`,
   `CombinatoryLogic.exists_not_isFreeOf_weakRed_and_traceInv_eq`) confirming sharpness of
   $x$-freeness.

2. **Absence of periodic and $\mathbf{Y}$-elements in $\mathcal{A}_{\mathbf{BMI}}$**:
   Defining $\omega := \mathrm{Tr}_x(\mathbf{M}\mathbf{M})$ (`CombinatoryLogic.ABMI.omega`), we
   prove that for every $r \ge 1$ and every $Y \in \mathcal{A}_{\mathbf{BMI}}$, the periodic-point
   identity $Y \star_x a = a^r \star_x (Y \star_x a)$ fails on at least one of the two witnesses
   $a \in \{x, \omega\}$
   (`CombinatoryLogic.ABMI.mul_var_ne_iterMulLeft_or_mul_omega_ne_iterMulLeft`,
   `CombinatoryLogic.ABMI.exists_mul_ne_iterMulLeft`). In particular, $\mathcal{A}_{\mathbf{BMI}}$
   is an infinite $\mathbf{BMI}$-algebra with no $\mathbf{Y}$-element
   (`CombinatoryLogic.ABMI.not_hasYElement`,
   `CombinatoryLogic.exists_infinite_bmiAlgebra_not_hasYElement`).

3. **Continuum cardinality and Löwenheim–Skolem spectrum**:
   We prove $|\mathrm{QTrace}| = 2^{\aleph_0}$ (`CombinatoryLogic.card_qTrace`),
   $|\mathcal{N}_{\mathbf{BMI}}(V)| = \aleph_0$ for countable $V$ (`CombinatoryLogic.card_nTerm`),
   and $|\mathcal{A}_{\mathbf{BMI}}| = 2^{\aleph_0}$ (`CombinatoryLogic.card_abmi`). Applying the
   first-order Löwenheim–Skolem theorem to $\mathcal{A}_{\mathbf{BMI}}$, we construct for every
   infinite cardinal $\kappa \ge \aleph_0$ a $\mathbf{BMI}$-algebra of cardinality $\kappa$ having
   no $\mathbf{Y}$-element (`CombinatoryLogic.exists_bmiAlgebra_card_eq_and_not_hasYElement`).

## Main declarations

- `CombinatoryLogic.BMITerm.IsFreeOf`, `CombinatoryLogic.BMITerm.isFreeOf_iff_countVar_eq_zero`:
  syntactic $x$-freeness of $\mathbf{BMI}$-terms and characterization via `BMITerm.countVar`.
- `CombinatoryLogic.traceInv_mul_var_ne_iterMulLeft_of_countVar_eq_zero`,
  `CombinatoryLogic.traceInv_mul_var_ne_iterMulLeft`: trace separation
  $\mathrm{Tr}_x(Y x) \neq \mathrm{Tr}_x(x^r (Y x))$ for $r \ge 1$ and $x$-free $Y$.
- `CombinatoryLogic.not_weakEq_iterMulLeft_of_isFreeOf`,
  `CombinatoryLogic.not_weakEq_iterMulLeft_castEmpty`,
  `CombinatoryLogic.not_exists_closed_bmi_fpc_of_var`,
  `CombinatoryLogic.not_exists_closed_bmi_fpc`,
  `CombinatoryLogic.not_exists_closed_bm_fpc`,
  `CombinatoryLogic.weakRed_and_traceInv_eq_nonFreeTerm`,
  `CombinatoryLogic.exists_not_isFreeOf_weakRed_and_traceInv_eq`: non-existence of $x$-free
  periodic-point and closed fixed-point combinators in $\mathbf{BMI}$ and $\mathbf{BM}$, together
  with sharpness of $x$-freeness.
- `CombinatoryLogic.ABMI.omega`,
  `CombinatoryLogic.ABMI.mul_var_ne_iterMulLeft_or_mul_omega_ne_iterMulLeft`,
  `CombinatoryLogic.ABMI.exists_mul_ne_iterMulLeft`,
  `CombinatoryLogic.ABMI.not_isYElement`,
  `CombinatoryLogic.ABMI.not_hasYElement`,
  `CombinatoryLogic.ABMI.instInfinite`,
  `CombinatoryLogic.exists_infinite_bmiAlgebra_not_hasYElement`: absence of periodic and
  $\mathbf{Y}$-elements in $\mathcal{A}_{\mathbf{BMI}}$ and existence of infinite
  $\mathbf{BMI}$-algebras without $\mathbf{Y}$-elements in every universe.
- `CombinatoryLogic.card_qTrace`, `CombinatoryLogic.card_nTerm`, `CombinatoryLogic.card_abmi`,
  `CombinatoryLogic.exists_bmiAlgebra_card_eq_and_not_hasYElement`: continuum cardinality of
  $\mathcal{A}_{\mathbf{BMI}}$ and existence of $\mathbf{Y}$-free $\mathbf{BMI}$-algebras of every
  infinite cardinality $\kappa \ge \aleph_0$.

## Source correspondence

Corresponds to `main.tex`:

- `\label{prob:Smullyan-problem}`: `CombinatoryLogic.not_exists_closed_bmi_fpc_of_var`,
  `CombinatoryLogic.not_exists_closed_bmi_fpc`, `CombinatoryLogic.not_exists_closed_bm_fpc`.
- `\label{prob:algebraic-Smullyan-problem}`, `\label{thm:intro-infinite-bmi-wo-y}`:
  `CombinatoryLogic.ABMI.not_hasYElement`,
  `CombinatoryLogic.exists_infinite_bmiAlgebra_not_hasYElement`.
- `\label{fact:no-periodic-point-combinator}`:
  `CombinatoryLogic.not_weakEq_iterMulLeft_of_isFreeOf`,
  `CombinatoryLogic.not_weakEq_iterMulLeft_castEmpty`.
- `\label{fact:trace-separation}`:
  `CombinatoryLogic.traceInv_mul_var_ne_iterMulLeft_of_countVar_eq_zero`,
  `CombinatoryLogic.traceInv_mul_var_ne_iterMulLeft`.
- `\label{thm:infinite-bmi-wo-y}`: `CombinatoryLogic.ABMI.omega`,
  `CombinatoryLogic.ABMI.mul_var_ne_iterMulLeft_or_mul_omega_ne_iterMulLeft`,
  `CombinatoryLogic.ABMI.exists_mul_ne_iterMulLeft`, `CombinatoryLogic.ABMI.not_isYElement`,
  `CombinatoryLogic.ABMI.not_hasYElement`.
- `\label{prop:cardinality-of-trace-algebra}`: `CombinatoryLogic.card_qTrace`,
  `CombinatoryLogic.card_nTerm`, `CombinatoryLogic.card_abmi`,
  `CombinatoryLogic.exists_bmiAlgebra_card_eq_and_not_hasYElement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

open scoped Cardinal

/-! ### Syntactic $x$-freeness on `BMITerm` -/

namespace BMITerm

section IsFreeOf

variable {V : Type*}

/-- Predicate asserting that a variable symbol $x \in V$ has no syntactic occurrences in a
$\mathbf{BMI}$-term ($x$-freeness). -/
def IsFreeOf (x : V) : BMITerm V → Prop
  | .var y => y ≠ x
  | .bConst | .mConst | .iConst => True
  | .app u v => u.IsFreeOf x ∧ v.IsFreeOf x

theorem isFreeOf_def (x : V) (t : BMITerm V) :
    t.IsFreeOf x = match t with
      | .var y => y ≠ x
      | .bConst | .mConst | .iConst => True
      | .app u v => u.IsFreeOf x ∧ v.IsFreeOf x := by
  cases t <;> rfl

@[simp, grind =] theorem isFreeOf_var_iff {x y : V} : (var y).IsFreeOf x ↔ y ≠ x := Iff.rfl
@[simp] theorem isFreeOf_bConst (x : V) : (bConst : BMITerm V).IsFreeOf x := trivial
@[simp] theorem isFreeOf_mConst (x : V) : (mConst : BMITerm V).IsFreeOf x := trivial
@[simp] theorem isFreeOf_iConst (x : V) : (iConst : BMITerm V).IsFreeOf x := trivial
@[simp, grind =] theorem isFreeOf_mul_iff {x : V} {u v : BMITerm V} :
    (u * v).IsFreeOf x ↔ u.IsFreeOf x ∧ v.IsFreeOf x := Iff.rfl

/-- Every embedded closed $\mathbf{BMI}$-term `t.castEmpty` is free of every variable $x \in V$. -/
@[simp] theorem isFreeOf_castEmpty (x : V) (t : BMITerm Empty) :
    (t.castEmpty : BMITerm V).IsFreeOf x := by
  induction t with
  | var y => exact y.elim
  | bConst | mConst | iConst => simp
  | app u v ihu ihv => simp [ihu, ihv]

end IsFreeOf

section IsFreeOfDecidable

variable {V : Type*} [DecidableEq V]

/-- Over a variable type with decidable equality, a $\mathbf{BMI}$-term is $x$-free if and only if
its $x$-occurrence count $|t|_x$ equals $0$. -/
@[simp, grind =]
theorem isFreeOf_iff_countVar_eq_zero {x : V} {t : BMITerm V} :
    t.IsFreeOf x ↔ t.countVar x = 0 := by
  induction t with
  | var y =>
    by_cases h : y = x
    · subst h; simp [IsFreeOf]
    · simp [IsFreeOf, h]
  | bConst | mConst | iConst => simp [IsFreeOf]
  | app u v ihu ihv => simp [IsFreeOf, ihu, ihv]

/-- Leftmost-innermost reduction preserves vanishing of `countVar x`. -/
theorem countVar_liIterate_eq_zero {x : V} {t : BMITerm V} (ht : t.countVar x = 0) (k : ℕ) :
    (t.liIterate k).countVar x = 0 := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    cases hinfo : (t.liIterate k).liStepInfo x 0 with
    | none =>
      have hnorm := (liStepInfo_eq_none_iff_isNormal x 0).mp hinfo
      rwa [liIterate_add t k 1, liIterate_of_isNormal hnorm 1]
    | some pair =>
      rcases pair with ⟨t', info⟩
      have hstep : (t.liIterate k).liStep? = some t' := by
        rw [liStep?_eq_map_fst_liStepInfo x 0, hinfo, Option.map_some]
      rw [liIterate_succ_eq_of_liStep? hstep, countVar_of_liStepInfo_eq_some x hinfo, ih,
        Nat.zero_add]
      cases info with
      | none => rfl
      | some pq =>
        rcases pq with ⟨p, q⟩
        have hb := (bounds_of_liStepInfo_eq_some_some x hinfo).2
        simp only [ih, Nat.add_zero] at hb
        simp only [Option.map_some, Option.getD_some]; omega

private lemma countVar_eq_zero_iff_of_weakStep {x : V} {u u' : BMITerm V} (h : WeakStep u u') :
    u'.countVar x = 0 ↔ u.countVar x = 0 := by
  refine ⟨fun hu' ↦ Nat.eq_zero_of_le_zero (hu' ▸ countVar_le_of_weakStep x h), fun hu ↦ ?_⟩
  induction h with
  | stepB a b c | stepM a =>
    simp only [countVar_mul, countVar_bConst, countVar_mConst] at hu ⊢; omega
  | stepI a => simpa using hu
  | appLeft _ ih =>
    simp only [countVar_mul, Nat.add_eq_zero_iff] at hu ⊢; exact ⟨ih hu.1, hu.2⟩
  | appRight _ ih =>
    simp only [countVar_mul, Nat.add_eq_zero_iff] at hu ⊢; exact ⟨hu.1, ih hu.2⟩

private lemma countVar_pos_iff_of_weakStep {x : V} {u u' : BMITerm V} (h : WeakStep u u') :
    0 < u'.countVar x ↔ 0 < u.countVar x := by
  have := countVar_eq_zero_iff_of_weakStep (x := x) h; omega

/-- Structural invariant asserting that in every sub-application `u * v`, if `u` contains `x`, then
so does `v`. -/
private def AllXEndWithX (x : V) : BMITerm V → Prop
  | .var _ | .bConst | .mConst | .iConst => True
  | .app u v => AllXEndWithX x u ∧ AllXEndWithX x v ∧ (0 < u.countVar x → 0 < v.countVar x)

private lemma allXEndWithX_mul_iff {x : V} {u v : BMITerm V} :
    AllXEndWithX x (u * v) ↔
      AllXEndWithX x u ∧ AllXEndWithX x v ∧ (0 < u.countVar x → 0 < v.countVar x) := Iff.rfl

private lemma allXEndWithX_of_countVar_eq_zero {x : V} {t : BMITerm V} (ht : t.countVar x = 0) :
    AllXEndWithX x t := by
  induction t with
  | var _ | bConst | mConst | iConst => trivial
  | app u v ihu ihv =>
    rw [app_eq_mul, countVar_mul, Nat.add_eq_zero_iff] at ht
    exact ⟨ihu ht.1, ihv ht.2, fun hpos ↦ absurd hpos (by omega)⟩

private lemma allXEndWithX_of_weakStep {x : V} {u u' : BMITerm V} (hs : WeakStep u u')
    (hu : AllXEndWithX x u) : AllXEndWithX x u' := by
  induction hs with
  | stepB a b c =>
    rcases allXEndWithX_mul_iff.mp hu with ⟨hab, hc, himp_c⟩
    rcases allXEndWithX_mul_iff.mp hab with ⟨ha0, hb, himp_b⟩
    rcases allXEndWithX_mul_iff.mp ha0 with ⟨_, ha, _⟩
    refine ⟨ha, ⟨hb, hc, fun hpos_b ↦ himp_c ?_⟩, fun hpos_a ↦ ?_⟩
    · simp only [countVar_mul, countVar_bConst]; omega
    · have := himp_b (by simp only [countVar_mul]; omega)
      simp only [countVar_mul]; omega
  | stepM a => rcases allXEndWithX_mul_iff.mp hu with ⟨_, ha, _⟩; exact ⟨ha, ha, id⟩
  | stepI a => exact (allXEndWithX_mul_iff.mp hu).2.1
  | appLeft hs ih =>
    rcases allXEndWithX_mul_iff.mp hu with ⟨hu₁, hv, himp⟩
    exact ⟨ih hu₁, hv, fun hpos ↦ himp ((countVar_pos_iff_of_weakStep hs).mp hpos)⟩
  | appRight hs ih =>
    rcases allXEndWithX_mul_iff.mp hu with ⟨hu₁, hv, himp⟩
    exact ⟨hu₁, ih hv, fun hpos ↦ (countVar_pos_iff_of_weakStep hs).mpr (himp hpos)⟩

private lemma allXEndWithX_of_weakRed {x : V} {u v : BMITerm V} (hr : WeakRed u v)
    (hu : AllXEndWithX x u) : AllXEndWithX x v := by
  induction hr with
  | refl => exact hu
  | tail _ hs ih => exact allXEndWithX_of_weakStep hs ih

private lemma allXEndWithX_liIterate {x : V} {t : BMITerm V} (ht : AllXEndWithX x t) (n : ℕ) :
    AllXEndWithX x (t.liIterate n) :=
  allXEndWithX_of_weakRed (weakRed_liIterate t n) ht

private def MStepAt (x : V) (t : BMITerm V) (k q : ℕ) : Prop :=
  ∃ t' p, (t.liIterate k).liStepInfo x 0 = some (t', some (p, q))

private lemma exists_liStepInfo_some_iff (x : V) (c : ℕ) (s : BMITerm V) (q : ℕ) :
    (∃ t' p, s.liStepInfo x c = some (t', some (p, q))) ↔
      ∃ t' p, s.liStepInfo x 0 = some (t', some (p, q)) := by
  have hshift := liStepInfo_add_beforeX x 0 c s
  rw [Nat.zero_add] at hshift; rw [hshift]
  refine ⟨fun ⟨t', p, h⟩ ↦ ?_, fun ⟨t', p, h⟩ ↦ ⟨t', p + c, by simp [h]⟩⟩
  rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨t₀, info₀⟩, h₀, hpair⟩
  simp only [Prod.mk.injEq, Option.map_eq_some_iff] at hpair
  rcases hpair with ⟨rfl, ⟨p₀, q₀⟩, rfl, hpq⟩
  exact ⟨t₀, p₀, hpq.2 ▸ h₀⟩

private lemma mStepAt_of_liIterate_eq {x : V} {t s : BMITerm V} {k m q : ℕ}
    (heq : t.liIterate k = s.liIterate m) : MStepAt x t k q ↔ MStepAt x s m q := by
  simp only [MStepAt, heq]

private lemma mStepAt_mul_of_isNormal_left_of_not_isNormal_right {x : V} {u v : BMITerm V}
    {k q : ℕ} (hu : u.IsNormal) (heq : (u * v).liIterate k = u * v.liIterate k)
    (hvn : ¬ (v.liIterate k).IsNormal) :
    MStepAt x (u * v) k q ↔ MStepAt x v k q := by
  simp only [MStepAt, heq, liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x 0 hu hvn,
    Nat.zero_add]
  refine ⟨fun ⟨t', p, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨v', info⟩, hv', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact (exists_liStepInfo_some_iff x (u.countVar x) (v.liIterate k) q).mp ⟨v', p, hv'⟩
  · rcases (exists_liStepInfo_some_iff x (u.countVar x) (v.liIterate k) q).mpr h with
      ⟨v', p, hv'⟩
    exact ⟨u * v', p, by simp [hv']⟩

private lemma mStepAt_mul_of_isNormal_left_of_not_hasLINormal_right {x : V} {u v : BMITerm V}
    (hu : u.IsNormal) (hv : ¬ v.HasLINormal) (k q : ℕ) :
    MStepAt x (u * v) k q ↔ MStepAt x v k q :=
  mStepAt_mul_of_isNormal_left_of_not_isNormal_right hu
    (liIterate_mul_of_isNormal_left_of_not_hasLINormal_right hu hv k) (fun h ↦ hv ⟨k, h⟩)

private lemma mStepAt_mul_of_isNormal_left_of_lt_normal {x : V} {u v : BMITerm V} {n k q : ℕ}
    (hu : u.IsNormal) (hmin : ∀ m < n, ¬ (v.liIterate m).IsNormal) (hk : k < n) :
    MStepAt x (u * v) k q ↔ MStepAt x v k q := by
  have heq : (u * v).liIterate k = u * v.liIterate k := by
    simpa using liIterate_mul_of_isNormal_left_of_liIterate_isNormal_right hu
      (fun m hm ↦ hmin m (hm.trans hk)) 0
  exact mStepAt_mul_of_isNormal_left_of_not_isNormal_right hu heq (hmin k hk)

private lemma countVar_add_le_liIterate_of_mStepAt {x : V} {t : BMITerm V} {k n q : ℕ}
    (hm : MStepAt x t k q) (hkn : k < n) :
    t.countVar x + q ≤ (t.liIterate n).countVar x := by
  rcases hm with ⟨t', p, hinfo⟩
  have hstep : (t.liIterate k).liStep? = some t' := by
    rw [liStep?_eq_map_fst_liStepInfo x 0, hinfo, Option.map_some]
  have hcv_succ : (t.liIterate (k + 1)).countVar x = (t.liIterate k).countVar x + q := by
    rw [liIterate_succ_eq_of_liStep? hstep]; simpa using countVar_of_liStepInfo_eq_some x hinfo
  have hcv_k := countVar_le_of_weakRed x (weakRed_liIterate t k)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkn)
  have hcv_n : (t.liIterate (k + 1)).countVar x ≤ (t.liIterate (k + 1 + d)).countVar x := by
    rw [liIterate_add t (k + 1) d]
    exact countVar_le_of_weakRed x (weakRed_liIterate (t.liIterate (k + 1)) d)
  change t.countVar x + q ≤ (t.liIterate (k + 1 + d)).countVar x; omega

private abbrev MStepAtSpec (x : V) (K : ℕ) (L R : BMITerm V) : Prop :=
  (∀ {k q}, k ≤ K → MStepAt x (L * R) k q → R.countVar x ≤ q) ∧
  (∀ {k q}, k ≤ K → 0 < L.countVar x → MStepAt x (L * R) k q → R.countVar x + 1 ≤ q) ∧
  (∀ {k₁ k₂ q₁ q₂}, k₁ < k₂ → k₂ ≤ K →
    MStepAt x (L * R) k₁ q₁ → MStepAt x (L * R) k₂ q₂ → q₁ < q₂)

private lemma mStepAtSpec_of_forall_not {x : V} {K : ℕ} {L R : BMITerm V}
    (hno : ∀ k q, ¬ MStepAt x (L * R) k q) : MStepAtSpec x K L R :=
  ⟨fun _ hm ↦ (hno _ _ hm).elim, fun _ _ hm ↦ (hno _ _ hm).elim,
    fun _ _ hm₁ _ ↦ (hno _ _ hm₁).elim⟩

private lemma mStepAtSpec_bConst_mul (x : V) {K : ℕ}
    (ih : ∀ m < K, ∀ {L R : BMITerm V}, L.IsNormal → R.IsNormal → AllXEndWithX x L →
      AllXEndWithX x R → 1 ≤ R.countVar x → MStepAtSpec x m L R)
    {L₁ L₂ R : BMITerm V} (hL : (bConst * L₁ * L₂).IsNormal) (hR : R.IsNormal)
    (hxL : AllXEndWithX x (bConst * L₁ * L₂)) (hxR : AllXEndWithX x R)
    (hRpos : 1 ≤ R.countVar x) : MStepAtSpec x K (bConst * L₁ * L₂) R := by
  have hL₂ : L₂.IsNormal := (isNormal_mul_iff.mp hL).2.2
  have hL₁ : L₁.IsNormal := (isNormal_mul_iff.mp (isNormal_mul_iff.mp hL).2.1).2.2
  rcases allXEndWithX_mul_iff.mp hxL with ⟨hxBL₁, hxL₂, himpL₁₂⟩
  have hxL₁ : AllXEndWithX x L₁ := (allXEndWithX_mul_iff.mp hxBL₁).2.1
  have hLpos_imp : 0 < (bConst * L₁ * L₂).countVar x → 0 < L₂.countVar x := by
    simp only [countVar_mul, countVar_bConst, Nat.zero_add] at himpL₁₂ ⊢
    intro hpos; by_cases h₁ : 0 < L₁.countVar x
    · exact himpL₁₂ h₁
    · omega
  have hstep := liStep?_bConst_mul_of_isNormal hL₁ hL₂ hR
  have hinfo0 := liStepInfo_bConst_mul_of_isNormal x 0 hL₁ hL₂ hR
  have hno0 : ∀ q, ¬ MStepAt x (bConst * L₁ * L₂ * R) 0 q := by
    rintro q ⟨t', p, h⟩; rw [liIterate_zero, hinfo0] at h; nomatch h
  have hmsucc : ∀ k' q,
      MStepAt x (bConst * L₁ * L₂ * R) (k' + 1) q ↔ MStepAt x (L₁ * (L₂ * R)) k' q :=
    fun k' q ↦ mStepAt_of_liIterate_eq (liIterate_succ_of_liStep? hstep k')
  by_cases hnorm2 : (L₂ * R).HasLINormal
  · rcases (L₂ * R).exists_liIterate_eq_liNormalOf hnorm2 with ⟨n, hmin, hn⟩
    let N := ((L₂ * R).liNormalOf hnorm2).val
    have hN_norm : N.IsNormal := ((L₂ * R).liNormalOf hnorm2).isNormal
    have hxN : AllXEndWithX x N := by
      have hxL₂R : AllXEndWithX x (L₂ * R) := ⟨hxL₂, hxR, fun _ ↦ by omega⟩
      change AllXEndWithX x ((L₂ * R).liNormalOf hnorm2).val; rw [← hn]
      exact allXEndWithX_liIterate hxL₂R n
    have hN_cv : L₂.countVar x + R.countVar x ≤ N.countVar x := by
      have := countVar_le_of_weakRed x (weakRed_liIterate (L₂ * R) n)
      rwa [hn, countVar_mul] at this
    have hNpos : 1 ≤ N.countVar x := by omega
    have hm_phase2 : ∀ m q, MStepAt x (L₁ * (L₂ * R)) (n + m) q ↔ MStepAt x (L₁ * N) m q :=
      fun m _ ↦ mStepAt_of_liIterate_eq <| by
        rw [liIterate_mul_of_isNormal_left_of_liIterate_isNormal_right hL₁ hmin m, hn]
    refine ⟨?_, ?_, ?_⟩
    · intro k q hkK hm
      cases k with
      | zero => exact (hno0 q hm).elim
      | succ k' =>
        have hm' := (hmsucc k' q).mp hm
        by_cases hk'n : k' < n
        · exact (ih k' (by omega) hL₂ hR hxL₂ hxR hRpos).1 le_rfl
            ((mStepAt_mul_of_isNormal_left_of_lt_normal hL₁ hmin hk'n).mp hm')
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hk'n)
          have hNq := (ih m (by omega) hL₁ hN_norm hxL₁ hxN hNpos).1 le_rfl ((hm_phase2 m q).mp hm')
          omega
    · intro k q hkK hLpos hm
      have hL₂pos := hLpos_imp hLpos
      cases k with
      | zero => exact (hno0 q hm).elim
      | succ k' =>
        have hm' := (hmsucc k' q).mp hm
        by_cases hk'n : k' < n
        · exact (ih k' (by omega) hL₂ hR hxL₂ hxR hRpos).2.1 le_rfl hL₂pos
            ((mStepAt_mul_of_isNormal_left_of_lt_normal hL₁ hmin hk'n).mp hm')
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hk'n)
          have hNq := (ih m (by omega) hL₁ hN_norm hxL₁ hxN hNpos).1 le_rfl ((hm_phase2 m q).mp hm')
          omega
    · intro k₁ k₂ q₁ q₂ hlt hk₂K hm₁ hm₂
      cases k₁ with
      | zero => exact (hno0 q₁ hm₁).elim
      | succ k₁' =>
        cases k₂ with
        | zero => omega
        | succ k₂' =>
          have hm₁' := (hmsucc k₁' q₁).mp hm₁; have hm₂' := (hmsucc k₂' q₂).mp hm₂
          by_cases hk₂'n : k₂' < n
          · exact (ih k₂' (by omega) hL₂ hR hxL₂ hxR hRpos).2.2 (by omega) le_rfl
              ((mStepAt_mul_of_isNormal_left_of_lt_normal hL₁ hmin (by omega)).mp hm₁')
              ((mStepAt_mul_of_isNormal_left_of_lt_normal hL₁ hmin hk₂'n).mp hm₂')
          · obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hk₂'n)
            have h₂ := (hm_phase2 m₂ q₂).mp hm₂'
            by_cases hk₁'n : k₁' < n
            · have h₁ := (mStepAt_mul_of_isNormal_left_of_lt_normal hL₁ hmin hk₁'n).mp hm₁'
              have hgrow : (L₂ * R).countVar x + q₁ ≤ N.countVar x := by
                have := countVar_add_le_liIterate_of_mStepAt h₁ hk₁'n; rwa [hn] at this
              have hNq₂ := (ih m₂ (by omega) hL₁ hN_norm hxL₁ hxN hNpos).1 le_rfl h₂
              rw [countVar_mul] at hgrow; omega
            · obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hk₁'n)
              exact (ih m₂ (by omega) hL₁ hN_norm hxL₁ hxN hNpos).2.2 (by omega) le_rfl
                ((hm_phase2 m₁ q₁).mp hm₁') h₂
  · have hm_red := mStepAt_mul_of_isNormal_left_of_not_hasLINormal_right (x := x) hL₁ hnorm2
    refine ⟨?_, ?_, ?_⟩
    · intro k q hkK hm
      cases k with
      | zero => exact (hno0 q hm).elim
      | succ k' =>
        exact (ih k' (by omega) hL₂ hR hxL₂ hxR hRpos).1 le_rfl
          ((hm_red k' q).mp ((hmsucc k' q).mp hm))
    · intro k q hkK hLpos hm
      cases k with
      | zero => exact (hno0 q hm).elim
      | succ k' =>
        exact (ih k' (by omega) hL₂ hR hxL₂ hxR hRpos).2.1 le_rfl (hLpos_imp hLpos)
          ((hm_red k' q).mp ((hmsucc k' q).mp hm))
    · intro k₁ k₂ q₁ q₂ hlt hk₂K hm₁ hm₂
      cases k₁ with
      | zero => exact (hno0 q₁ hm₁).elim
      | succ k₁' =>
        cases k₂ with
        | zero => omega
        | succ k₂' =>
          exact (ih k₂' (by omega) hL₂ hR hxL₂ hxR hRpos).2.2 (by omega) le_rfl
            ((hm_red k₁' q₁).mp ((hmsucc k₁' q₁).mp hm₁))
            ((hm_red k₂' q₂).mp ((hmsucc k₂' q₂).mp hm₂))

private lemma mStepAt_growth_and_strictMono (x : V) (K : ℕ) :
    ∀ {L R : BMITerm V}, L.IsNormal → R.IsNormal → AllXEndWithX x L → AllXEndWithX x R →
      1 ≤ R.countVar x → MStepAtSpec x K L R := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro L R hL hR hxL hxR hRpos
    by_cases hLR : (L * R).IsNormal
    · refine mStepAtSpec_of_forall_not fun k q ⟨t', p, hinfo⟩ ↦ ?_
      rw [liIterate_of_isNormal hLR k, (liStepInfo_eq_none_iff_isNormal x 0).mpr hLR] at hinfo
      nomatch hLR, hinfo
    · have hred : (L * R).IsRootRedex := by by_contra hnred; exact hLR ⟨hnred, hL, hR⟩
      rcases isRootRedex_iff.mp hred with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨L₁, L₂, w, hw⟩
      · rw [mul_inj] at hw; rcases hw with ⟨rfl, rfl⟩
        have hstep := liStep?_mConst_mul_of_isNormal hR
        have hinfo0 := liStepInfo_mConst_mul_of_isNormal x 0 hR
        have hm0 : ∀ {q}, MStepAt x (mConst * R) 0 q → q = R.countVar x := by
          rintro q ⟨t', p, h⟩; rw [liIterate_zero, hinfo0] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2.symm
        have hmsucc : ∀ k' q, MStepAt x (mConst * R) (k' + 1) q ↔ MStepAt x (R * R) k' q :=
          fun k' q ↦ mStepAt_of_liIterate_eq (liIterate_succ_of_liStep? hstep k')
        refine ⟨?_, ?_, ?_⟩
        · intro k q hkK hm
          cases k with
          | zero => have := hm0 hm; omega
          | succ k' =>
            have hih := (ih k' (by omega) hR hR hxR hxR hRpos).2.1 le_rfl (by omega)
              ((hmsucc k' q).mp hm)
            omega
        · intro _ _ _ hLpos _
          nomatch hLpos
        · intro k₁ k₂ q₁ q₂ hlt hk₂K hm₁ hm₂
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            have hm₂' := (hmsucc k₂' q₂).mp hm₂
            cases k₁ with
            | zero =>
              have hq₁ := hm0 hm₁
              have hih := (ih k₂' (by omega) hR hR hxR hxR hRpos).2.1 le_rfl (by omega) hm₂'
              omega
            | succ k₁' =>
              exact (ih k₂' (by omega) hR hR hxR hxR hRpos).2.2 (by omega) le_rfl
                ((hmsucc k₁' q₁).mp hm₁) hm₂'
      · rw [mul_inj] at hw; rcases hw with ⟨rfl, rfl⟩
        have hstep := liStep?_iConst_mul_of_isNormal hR
        have hinfo0 := liStepInfo_iConst_mul_of_isNormal x 0 hR
        refine mStepAtSpec_of_forall_not fun k q ↦ ?_
        cases k with
        | zero => rintro ⟨t', p, h⟩; rw [liIterate_zero, hinfo0] at h; nomatch h
        | succ k' =>
          rintro ⟨t', p, h⟩
          rw [liIterate_succ_of_liStep? hstep k', liIterate_of_isNormal hR k',
            (liStepInfo_eq_none_iff_isNormal x 0).mpr hR] at h
          nomatch h
      · rw [mul_inj] at hw; rcases hw with ⟨rfl, rfl⟩
        exact mStepAtSpec_bConst_mul x ih hL hR hxL hxR hRpos

end IsFreeOfDecidable

end BMITerm

/-! ### Syntactic trace separation and absence of periodic-point / fixed-point combinators -/

section TraceSeparation

/-- For every $r \ge 1$ and every term $Y \in \mathcal{T}_{\mathbf{BMI}}(V)$ with $|Y|_x = 0$, the
$x$-trace invariant separates $Y x$ from $x^r (Y x)$. -/
theorem traceInv_mul_var_ne_iterMulLeft_of_countVar_eq_zero {V : Type*} [DecidableEq V] (x : V)
    {r : ℕ} (hr : 1 ≤ r) {Y : BMITerm V} (hY : Y.countVar x = 0) :
    traceInv x (Y * .var x) ≠ traceInv x (iterMulLeft (.var x) r (Y * .var x)) := by
  let u : BMITerm V := Y * .var x
  intro heq
  by_cases hu : u.HasLINormal
  · rcases u.exists_liIterate_eq_liNormalOf hu with ⟨n, _, hn⟩
    let N := u.liNormalOf hu
    have htr : traceInv x u = .inl N := (traceInv_eq_inl_iff x).mpr ⟨n, hn⟩
    rw [htr, traceInv_iterMulLeft_var_of_eq_inl x htr r, ABMI.inl.injEq, NTerm.ext_iff] at heq
    have hcv := congrArg (BMITerm.countVar x) heq
    simp only [BMITerm.countVar_iterMulLeft, BMITerm.countVar_var_self, Nat.mul_one] at hcv
    omega
  · by_cases hYnorm : Y.HasLINormal
    · rcases Y.exists_liIterate_eq_liNormalOf hYnorm with ⟨nY, _, hnY⟩
      let NY := (Y.liNormalOf hYnorm).val
      have hNY_norm : NY.IsNormal := (Y.liNormalOf hYnorm).isNormal
      have hNY_cv : NY.countVar x = 0 := by
        change (Y.liNormalOf hYnorm).val.countVar x = 0
        rw [← hnY]; exact BMITerm.countVar_liIterate_eq_zero hY nY
      have htrY : traceInv x Y = .inl (Y.liNormalOf hYnorm) :=
        (traceInv_eq_inl_iff x).mpr ⟨nY, hnY⟩
      have htr_u : traceInv x u = traceInv x (NY * .var x) := by
        change traceInv x (Y * .var x) = traceInv x (NY * .var x)
        rw [traceInv_mul_eq, htrY, traceInv_var, ABMI.inl_mul_inl, NTerm.val_var]
      have hnot_NYx : ¬ (NY * .var x).HasLINormal := by
        rintro ⟨m, hm⟩
        have htr_inl : traceInv x (NY * .var x) = .inl ⟨(NY * .var x).liIterate m, hm⟩ :=
          (traceInv_eq_inl_iff x).mpr ⟨m, rfl⟩
        rw [traceInv_of_not_hasLINormal x hu, htr_inl] at htr_u; nomatch htr_u
      have htr_inr : traceInv x u = .inr (QTrace.mk ((NY * .var x).trace x)) :=
        htr_u.trans (traceInv_of_not_hasLINormal x hnot_NYx)
      rw [htr_inr, traceInv_iterMulLeft_var_of_eq_inr x htr_inr r, ABMI.inr.injEq, shiftQ_mk,
        QTrace.mk_eq_mk_iff] at heq
      have hmono : ∀ m n : ℕ, 0 ≤ m → m < n →
          ((NY * .var x).trace x m).2 < ((NY * .var x).trace x n).2 := by
        intro m n _ hmn
        let k₁ := (NY * .var x).mStepIndex m; let k₂ := (NY * .var x).mStepIndex n
        have hklt : k₁ < k₂ := BMITerm.strictMono_mStepIndex (NY * .var x) hmn
        have hm₁ : BMITerm.MStepAt x (NY * .var x) k₁ (((NY * .var x).trace x m).2) :=
          ⟨_, ((NY * .var x).trace x m).1, BMITerm.liStepInfo_mStepIndex x hnot_NYx m⟩
        have hm₂ : BMITerm.MStepAt x (NY * .var x) k₂ (((NY * .var x).trace x n).2) :=
          ⟨_, ((NY * .var x).trace x n).1, BMITerm.liStepInfo_mStepIndex x hnot_NYx n⟩
        exact (BMITerm.mStepAt_growth_and_strictMono x k₂ hNY_norm (BMITerm.isNormal_var x)
          (BMITerm.allXEndWithX_of_countVar_eq_zero hNY_cv) trivial (by simp)).2.2 hklt le_rfl
          hm₁ hm₂
      exact not_tailEquiv_shiftSeq_of_eventually_strictMono_snd hr hmono heq.symm
    · have htr_u : traceInv x u = .inr (QTrace.mk (Y.trace x)) := by
        change traceInv x (Y * .var x) = .inr (QTrace.mk (Y.trace x))
        rw [traceInv_mul_eq, traceInv_of_not_hasLINormal x hYnorm, ABMI.inr_mul]
      rw [htr_u, traceInv_iterMulLeft_var_of_eq_inr x htr_u r, ABMI.inr.injEq, shiftQ_mk,
        QTrace.mk_eq_mk_iff] at heq
      have hB : ∀ i ≥ 0, (Y.trace x i).1 ≤ 0 := fun i _ ↦ by
        have hle := BMITerm.trace_fst_add_snd_le_countVar x hYnorm i
        rw [BMITerm.countVar_liIterate_eq_zero hY] at hle; omega
      exact not_tailEquiv_shiftSeq_of_bounded hr hB heq.symm

/-- Trace separation for $x$-free $\mathbf{BMI}$-terms: for every $r \ge 1$ and every $x$-free term
$Y \in \mathcal{T}_{\mathbf{BMI}}(V)$, $\mathrm{Tr}_x(Y x) \neq \mathrm{Tr}_x(x^r (Y x))$. -/
theorem traceInv_mul_var_ne_iterMulLeft {V : Type*} [DecidableEq V] (x : V) {r : ℕ} (hr : 1 ≤ r)
    {Y : BMITerm V} (hY : Y.IsFreeOf x) :
    traceInv x (Y * .var x) ≠ traceInv x (iterMulLeft (.var x) r (Y * .var x)) :=
  traceInv_mul_var_ne_iterMulLeft_of_countVar_eq_zero x hr
    (BMITerm.isFreeOf_iff_countVar_eq_zero.mp hY)

/-- Absence of periodic-point combinators in the $\mathbf{BMI}$-fragment: for every variable symbol
$x \in V$, every $r \ge 1$, and every $x$-free $\mathbf{BMI}$-term $Y$,
$Y x \neq_w x^r (Y x)$. -/
theorem not_weakEq_iterMulLeft_of_isFreeOf {V : Type*} (x : V) {r : ℕ} (hr : 1 ≤ r)
    {Y : BMITerm V} (hY : Y.IsFreeOf x) :
    ¬ BMITerm.WeakEq (Y * .var x) (iterMulLeft (.var x) r (Y * .var x)) := by
  classical
  intro hw
  exact traceInv_mul_var_ne_iterMulLeft x hr hY (traceInv_eq_of_weakEq x hw)

/-- For every variable symbol $x \in V$ and every $x$-free $\mathbf{BMI}$-term $Y$,
$Y x \neq_w x (Y x)$. -/
theorem not_weakEq_mul_var_of_isFreeOf {V : Type*} (x : V) {Y : BMITerm V} (hY : Y.IsFreeOf x) :
    ¬ BMITerm.WeakEq (Y * .var x) (.var x * (Y * .var x)) :=
  not_weakEq_iterMulLeft_of_isFreeOf x le_rfl hY

/-- No closed $\mathbf{BMI}$-term $Y$ satisfies $Y x =_w x^r (Y x)$ for $r \ge 1$ and $x \in V$. -/
theorem not_weakEq_iterMulLeft_castEmpty {V : Type*} (x : V) {r : ℕ} (hr : 1 ≤ r)
    (Y : BMITerm Empty) :
    ¬ BMITerm.WeakEq (Y.castEmpty * .var x) (iterMulLeft (.var x) r (Y.castEmpty * .var x)) :=
  not_weakEq_iterMulLeft_of_isFreeOf x hr (BMITerm.isFreeOf_castEmpty x Y)

/-- Negative resolution of Smullyan's fixed-point combinator problem over any variable symbol
$x \in V$: there is no closed $\mathbf{BMI}$-term $Y$ such that $Y x =_w x (Y x)$. -/
theorem not_exists_closed_bmi_fpc_of_var {V : Type*} (x : V) :
    ¬ ∃ Y : BMITerm Empty,
      BMITerm.WeakEq (Y.castEmpty * .var x) (.var x * (Y.castEmpty * .var x)) :=
  fun ⟨Y, hY⟩ ↦ not_weakEq_iterMulLeft_castEmpty x le_rfl Y hY

/-- Negative resolution of Smullyan's fixed-point combinator problem in the $\mathbf{BMI}$-fragment
over a fresh variable in `Unit`. -/
theorem not_exists_closed_bmi_fpc :
    ¬ ∃ Y : BMITerm Empty,
      BMITerm.WeakEq ((Y.castEmpty : BMITerm Unit) * .var ())
        (.var () * (Y.castEmpty * .var ())) :=
  not_exists_closed_bmi_fpc_of_var ()

/-- No closed $\mathbf{BM}$-term $Y$ satisfies $Y x =_w x^r (Y x)$ for $r \ge 1$ and $x \in V$. -/
theorem not_weakEq_iterMulLeft_bm_castEmpty {V : Type*} (x : V) {r : ℕ} (hr : 1 ≤ r)
    (Y : BMTerm Empty) :
    ¬ BMTerm.WeakEq (Y.castEmpty * .var x) (iterMulLeft (.var x) r (Y.castEmpty * .var x)) := by
  intro hw
  have hbmi := hw.toBMI
  simp only [BMTerm.toBMI_mul, BMTerm.toBMI_castEmpty, BMTerm.toBMI_var,
    BMTerm.toBMI_iterMulLeft] at hbmi
  exact not_weakEq_iterMulLeft_castEmpty x hr Y.toBMI hbmi

/-- There is no closed fixed-point combinator in the $\mathbf{BM}$-fragment. -/
theorem not_exists_closed_bm_fpc :
    ¬ ∃ Y : BMTerm Empty,
      BMTerm.WeakEq ((Y.castEmpty : BMTerm Unit) * .var ())
        (.var () * (Y.castEmpty * .var ())) :=
  fun ⟨Y, hY⟩ ↦ not_weakEq_iterMulLeft_bm_castEmpty () le_rfl Y hY

/-- Concrete non-$x$-free fixed-point term $u := \mathbf{M}(\mathbf{B} x \mathbf{M})$ satisfying
$u \to_w^* x u$ and $\mathrm{Tr}_x(u) = \mathrm{Tr}_x(x u)$. -/
theorem weakRed_and_traceInv_eq_nonFreeTerm {V : Type*} [DecidableEq V] (x : V) :
    let u : BMITerm V := .mConst * (.bConst * .var x * .mConst)
    ¬ u.IsFreeOf x ∧ BMITerm.WeakRed u (.var x * u) ∧ traceInv x u = traceInv x (.var x * u) := by
  intro u
  have hred : BMITerm.WeakRed u (.var x * u) :=
    BMITerm.WeakRed.head (.stepM (.bConst * .var x * .mConst))
      (BMITerm.WeakRed.single (.stepB (.var x) .mConst (.bConst * .var x * .mConst)))
  exact ⟨by simp [u], hred, traceInv_eq_of_weakRed x hred⟩

/-- Sharpness of the $x$-freeness hypothesis `Y.IsFreeOf x`: the explicit non-$x$-free term
$Y := A A$ with $A := \mathbf{B}(\mathbf{B} x)\mathbf{M}$ satisfies
$Y x \to_w^* x^r (Y x)$ and $\mathrm{Tr}_x(Y x) = \mathrm{Tr}_x(x^r (Y x))$ for every
$r \in \mathbb{N}$. -/
theorem exists_not_isFreeOf_weakRed_and_traceInv_eq {V : Type*} [DecidableEq V] (x : V) :
    ∃ Y : BMITerm V, ¬ Y.IsFreeOf x ∧
      ∀ r : ℕ, BMITerm.WeakRed (Y * .var x) (iterMulLeft (.var x) r (Y * .var x)) ∧
        traceInv x (Y * .var x) = traceInv x (iterMulLeft (.var x) r (Y * .var x)) := by
  let A : BMITerm V := .bConst * (.bConst * .var x) * .mConst
  let Y : BMITerm V := A * A
  have hstep1 : BMITerm.WeakRed (Y * .var x) (.var x * (Y * .var x)) :=
    BMITerm.WeakRed.head (.appLeft (.stepB (.bConst * .var x) .mConst A))
      (BMITerm.WeakRed.head (.stepB (.var x) (.mConst * A) (.var x))
        (BMITerm.WeakRed.single (.appRight (.appLeft (.stepM A)))))
  have hiter : ∀ r : ℕ, BMITerm.WeakRed (Y * .var x) (iterMulLeft (.var x) r (Y * .var x)) :=
    fun r ↦ by
      induction r with
      | zero => rfl
      | succ _ ih => exact hstep1.trans (BMITerm.WeakRed.mul_right (.var x) ih)
  exact ⟨Y, by simp [Y, A], fun r ↦ ⟨hiter r, traceInv_eq_of_weakRed x (hiter r)⟩⟩

end TraceSeparation

/-! ### Absence of periodic and $\mathbf{Y}$-elements in $\mathcal{A}_{\mathbf{BMI}}$ -/

namespace ABMI

section NoYElement

variable {V : Type*} [DecidableEq V]

/-- The canonical non-normalizing element $\omega := \mathrm{Tr}_x(\mathbf{M}\mathbf{M}) \in
\mathcal{A}_{\mathbf{BMI}}$. -/
noncomputable def omega (x : V) : ABMI x := traceInv x (.mConst * .mConst)

theorem omega_def (x : V) : omega x = traceInv x (.mConst * .mConst) := rfl

@[simp, grind =]
theorem omega_eq_inr_constZero (x : V) : omega x = .inr QTrace.constZero :=
  traceInv_mComb_mul_mComb x

/-- Two-witness periodic-point separation in $\mathcal{A}_{\mathbf{BMI}}$: for every $r \ge 1$ and
every $Y \in \mathcal{A}_{\mathbf{BMI}}$, either $Y \star_x x \neq x^r \star_x (Y \star_x x)$ or
$Y \star_x \omega \neq \omega^r \star_x (Y \star_x \omega)$. -/
theorem mul_var_ne_iterMulLeft_or_mul_omega_ne_iterMulLeft (x : V) {r : ℕ} (hr : 1 ≤ r)
    (Y : ABMI x) :
    Y * .inl (.var x) ≠ iterMulLeft (.inl (.var x)) r (Y * .inl (.var x)) ∨
      Y * omega x ≠ iterMulLeft (omega x) r (Y * omega x) := by
  rw [Classical.or_iff_not_imp_right, not_not]
  intro hω
  rw [omega_eq_inr_constZero, iterMulLeft_inr x QTrace.constZero hr] at hω
  rcases Y with NY | q
  · rw [inl_mul_inr, inr.injEq] at hω
    have hcv : NY.val.countVar x = 0 := by
      by_contra hne
      exact shiftQ_constZero_ne_self (Nat.pos_of_ne_zero hne) hω
    rw [inl_mul_inl, NTerm.val_var, ← traceInv_iterMulLeft_var]
    exact traceInv_mul_var_ne_iterMulLeft_of_countVar_eq_zero x hr hcv
  · rw [inr_mul, inr.injEq] at hω; subst hω
    rw [inr_mul, iterMulLeft_var_inr, ne_eq, inr.injEq]
    exact (shiftQ_constZero_ne_self hr).symm

/-- For every $r \ge 1$ and every $Y \in \mathcal{A}_{\mathbf{BMI}}$, there exists
$a \in \mathcal{A}_{\mathbf{BMI}}$ such that $Y \star_x a \neq a^r \star_x (Y \star_x a)$. -/
theorem exists_mul_ne_iterMulLeft (x : V) {r : ℕ} (hr : 1 ≤ r) (Y : ABMI x) :
    ∃ a : ABMI x, Y * a ≠ iterMulLeft a r (Y * a) := by
  rcases mul_var_ne_iterMulLeft_or_mul_omega_ne_iterMulLeft x hr Y with hx | hω
  · exact ⟨.inl (.var x), hx⟩
  · exact ⟨omega x, hω⟩

/-- No element of $\mathcal{A}_{\mathbf{BMI}}$ is a $\mathbf{Y}$-element. -/
theorem not_isYElement (x : V) (Y : ABMI x) : ¬ IsYElement Y := by
  intro hY
  rcases exists_mul_ne_iterMulLeft x le_rfl Y with ⟨a, ha⟩
  exact ha (by simpa using hY a)

/-- The trace $\mathbf{BMI}$-algebra $\mathcal{A}_{\mathbf{BMI}}$ has no $\mathbf{Y}$-element. -/
theorem not_hasYElement (x : V) : ¬ HasYElement (ABMI x) :=
  fun ⟨Y, hY⟩ ↦ not_isYElement x Y hY

end NoYElement

/-- The trace algebra carrier `ABMI x` is infinite for every variable type $V$ and $x \in V$. -/
instance instInfinite {V : Type*} (x : V) : Infinite (ABMI x) :=
  Infinite.of_injective ABMI.inl fun _ _ ↦ ABMI.inl.inj

end ABMI

/-- Negative resolution of the algebraic Smullyan problem across every universe: there exists an
infinite $\mathbf{BMI}$-algebra that has no $\mathbf{Y}$-element. -/
theorem exists_infinite_bmiAlgebra_not_hasYElement.{u} :
    ∃ (A : Type u) (_ : BMIAlgebra A), Infinite A ∧ ¬ HasYElement A :=
  ⟨ULift.{u} (ABMI (0 : ℕ)), inferInstance,
    Infinite.of_injective ULift.up ULift.up_injective,
    mt hasYElement_ulift_iff.mp (ABMI.not_hasYElement (0 : ℕ))⟩

/-! ### Continuum cardinality of $\mathcal{A}_{\mathbf{BMI}}$ -/

section Cardinality

universe u

private def encodePrefix (α : ℕ → ℕ) : ℕ → ℕ
  | 0 => α 0
  | n + 1 => Nat.pair (encodePrefix α n) (α (n + 1))

private lemma eq_of_encodePrefix_eq {α β : ℕ → ℕ} {m : ℕ}
    (h : encodePrefix α m = encodePrefix β m) : ∀ j ≤ m, α j = β j := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h
  | succ m ih =>
    have hpair : (encodePrefix α m, α (m + 1)) = (encodePrefix β m, β (m + 1)) := by
      simpa only [encodePrefix, Nat.unpair_pair] using congrArg Nat.unpair h
    rcases Prod.mk.inj hpair with ⟨hm, hsucc⟩
    intro j hj; rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hsucc
    · exact ih hm j (by omega)

private def embedSeqToQTrace (α : ℕ → ℕ) : QTrace :=
  QTrace.mk fun i ↦ (encodePrefix α i, i)

private lemma injective_embedSeqToQTrace : Function.Injective embedSeqToQTrace := by
  intro α β h
  simp only [embedSeqToQTrace, QTrace.mk_eq_mk_iff, tailEquiv_iff, Prod.mk.injEq] at h
  rcases h with ⟨i₀, j₀, hk⟩
  have hij : i₀ = j₀ := by have := (hk 0).2; omega
  subst hij; funext n
  exact eq_of_encodePrefix_eq (hk n).1 n (Nat.le_add_left n i₀)

/-- The quotient trace space $\mathrm{QTrace} =
(\mathbb{N} \times \mathbb{N})^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$ has continuum cardinality
$2^{\aleph_0}$. -/
theorem card_qTrace : Cardinal.mk QTrace = Cardinal.continuum := by
  apply le_antisymm
  · refine (Cardinal.mk_le_of_surjective QTrace.surjective_mk).trans ?_
    rw [Cardinal.mk_arrow, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.aleph0_mul_aleph0, Cardinal.aleph0_power_aleph0]
  · have hle := Cardinal.mk_le_of_injective injective_embedSeqToQTrace
    rwa [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.aleph0_power_aleph0] at hle

/-- Over any countable variable type $V$, the normal term space $\mathcal{N}_{\mathbf{BMI}}(V)$ has
cardinality $\aleph_0$. -/
theorem card_nTerm {V : Type u} [Countable V] : Cardinal.mk (NTerm V) = ℵ₀ :=
  Cardinal.mk_eq_aleph0 (NTerm V)

/-- Over any countable variable type $V$, the trace algebra $\mathcal{A}_{\mathbf{BMI}}$ has
continuum cardinality $2^{\aleph_0}$. -/
theorem card_abmi {V : Type u} [Countable V] (x : V) :
    Cardinal.mk (ABMI x) = Cardinal.continuum := by
  rw [Cardinal.mk_congr (ABMI.equivSum x), Cardinal.mk_sum, card_nTerm, card_qTrace,
    Cardinal.lift_aleph0, Cardinal.lift_continuum, Cardinal.aleph0_add_continuum]

end Cardinality

/-! ### Löwenheim–Skolem spectrum of $\mathbf{Y}$-free $\mathbf{BMI}$-algebras -/

section LowenheimSkolem

open FirstOrder.Language BoundedFormula Term

private inductive BMIFunc : ℕ → Type
  | b : BMIFunc 0
  | m : BMIFunc 0
  | i : BMIFunc 0
  | mul : BMIFunc 2

private abbrev bmiLang : FirstOrder.Language.{0, 0} where
  Functions := BMIFunc
  Relations _ := Empty

private lemma card_bmiLang_le_aleph0 : bmiLang.card ≤ ℵ₀ := by
  have hF : Countable (Σ l, BMIFunc l) :=
    Function.Injective.countable
      (f := fun | ⟨_, .b⟩ => (0 : Fin 4) | ⟨_, .m⟩ => 1 | ⟨_, .i⟩ => 2 | ⟨_, .mul⟩ => 3)
      fun s₁ s₂ h ↦ by
        rcases s₁ with ⟨_, _ | _ | _ | _⟩ <;> rcases s₂ with ⟨_, _ | _ | _ | _⟩ <;>
          first | rfl | nomatch h
  have hR : ∀ l : ℕ, Countable (bmiLang.Relations l) := fun _ ↦ inferInstanceAs (Countable Empty)
  have : Countable bmiLang.Symbols := inferInstance
  exact Cardinal.mk_le_aleph0

@[instance_reducible]
private def bmiLangStructure (M : Type*) [BMIAlgebra M] : bmiLang.Structure M where
  funMap
    | .b, _ => bComb
    | .m, _ => mComb
    | .i, _ => iComb
    | .mul, xs => xs 0 * xs 1
  RelMap r _ := r.elim

private def bmiLangMul {M : Type*} [bmiLang.Structure M] (a b : M) : M :=
  Structure.funMap (L := bmiLang) BMIFunc.mul ![a, b]

private def bmiLangConst {M : Type*} [bmiLang.Structure M] (c : BMIFunc 0) : M :=
  constantMap (L := bmiLang) c

private def bmiLangTermApp {n : ℕ}
    (t₁ t₂ : bmiLang.Term (Empty ⊕ Fin n)) : bmiLang.Term (Empty ⊕ Fin n) :=
  Functions.apply₂ (L := bmiLang) BMIFunc.mul t₁ t₂

private def bmiLangTermConst {n : ℕ} (c : BMIFunc 0) : bmiLang.Term (Empty ⊕ Fin n) :=
  Constants.term (L := bmiLang) c

private def bmiLangTermBVar {n : ℕ} (i : Fin n) : bmiLang.Term (Empty ⊕ Fin n) :=
  .var (Sum.inr i)

private def bmiSentB : bmiLang.Sentence :=
  let x₀ : bmiLang.Term (Empty ⊕ Fin 3) :=
    bmiLangTermBVar (Fin.castSucc (Fin.castSucc (Fin.last 0)))
  let x₁ : bmiLang.Term (Empty ⊕ Fin 3) := bmiLangTermBVar (Fin.castSucc (Fin.last 1))
  let x₂ : bmiLang.Term (Empty ⊕ Fin 3) := bmiLangTermBVar (Fin.last 2)
  (bdEqual
    (bmiLangTermApp (bmiLangTermApp (bmiLangTermApp (bmiLangTermConst .b) x₀) x₁) x₂)
    (bmiLangTermApp x₀ (bmiLangTermApp x₁ x₂))).all.all.all

private def bmiSentM : bmiLang.Sentence :=
  let x₀ : bmiLang.Term (Empty ⊕ Fin 1) := bmiLangTermBVar (Fin.last 0)
  (bdEqual (bmiLangTermApp (bmiLangTermConst .m) x₀) (bmiLangTermApp x₀ x₀)).all

private def bmiSentI : bmiLang.Sentence :=
  let x₀ : bmiLang.Term (Empty ⊕ Fin 1) := bmiLangTermBVar (Fin.last 0)
  (bdEqual (bmiLangTermApp (bmiLangTermConst .i) x₀) x₀).all

private def bmiSentNoY : bmiLang.Sentence :=
  let y₀ : bmiLang.Term (Empty ⊕ Fin 2) := bmiLangTermBVar (Fin.castSucc (Fin.last 0))
  let x₁ : bmiLang.Term (Empty ⊕ Fin 2) := bmiLangTermBVar (Fin.last 1)
  (BoundedFormula.not
    (bdEqual (bmiLangTermApp y₀ x₁) (bmiLangTermApp x₁ (bmiLangTermApp y₀ x₁))).all).all

private lemma realize_bmiSentB {M : Type*} [bmiLang.Structure M] :
    M ⊨ bmiSentB ↔ ∀ x y z : M,
      bmiLangMul (bmiLangMul (bmiLangMul (bmiLangConst .b) x) y) z =
        bmiLangMul x (bmiLangMul y z) := by
  simp only [Sentence.Realize, Formula.Realize, bmiSentB, bmiLangTermApp, bmiLangTermConst,
    bmiLangTermBVar, bmiLangMul, bmiLangConst, realize_all, realize_bdEqual,
    realize_functions_apply₂, realize_constants, realize_var, Sum.elim_inr]; rfl

private lemma realize_bmiSentM {M : Type*} [bmiLang.Structure M] :
    M ⊨ bmiSentM ↔ ∀ x : M, bmiLangMul (bmiLangConst .m) x = bmiLangMul x x := by
  simp only [Sentence.Realize, Formula.Realize, bmiSentM, bmiLangTermApp, bmiLangTermConst,
    bmiLangTermBVar, bmiLangMul, bmiLangConst, realize_all, realize_bdEqual,
    realize_functions_apply₂, realize_constants, realize_var, Sum.elim_inr]; rfl

private lemma realize_bmiSentI {M : Type*} [bmiLang.Structure M] :
    M ⊨ bmiSentI ↔ ∀ x : M, bmiLangMul (bmiLangConst .i) x = x := by
  simp only [Sentence.Realize, Formula.Realize, bmiSentI, bmiLangTermApp, bmiLangTermConst,
    bmiLangTermBVar, bmiLangMul, bmiLangConst, realize_all, realize_bdEqual,
    realize_functions_apply₂, realize_constants, realize_var, Sum.elim_inr]; rfl

private lemma realize_bmiSentNoY {M : Type*} [bmiLang.Structure M] :
    M ⊨ bmiSentNoY ↔ ∀ y : M, ¬ ∀ x : M, bmiLangMul y x = bmiLangMul x (bmiLangMul y x) := by
  simp only [Sentence.Realize, Formula.Realize, bmiSentNoY, bmiLangTermApp, bmiLangTermBVar,
    bmiLangMul, realize_all, realize_not, realize_bdEqual, realize_functions_apply₂, realize_var,
    Sum.elim_inr]; rfl

/-- By the Löwenheim–Skolem theorem applied to $\mathcal{A}_{\mathbf{BMI}}$, for every infinite
cardinal $\kappa \ge \aleph_0$ there exists a $\mathbf{BMI}$-algebra of cardinality $\kappa$ that
has no $\mathbf{Y}$-element. -/
theorem exists_bmiAlgebra_card_eq_and_not_hasYElement.{u} (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (A : Type u) (_ : BMIAlgebra A), Cardinal.mk A = κ ∧ ¬ HasYElement A := by
  let M₀ := ABMI (0 : ℕ)
  let _ : bmiLang.Structure M₀ := bmiLangStructure M₀
  have hcard : Cardinal.lift.{u, 0} bmiLang.card ≤ Cardinal.lift.{0, u} κ :=
    calc
      Cardinal.lift.{u, 0} bmiLang.card ≤ Cardinal.lift.{u, 0} ℵ₀ :=
        Cardinal.lift_le.mpr card_bmiLang_le_aleph0
      _ = ℵ₀ := Cardinal.lift_aleph0
      _ ≤ κ := hκ
      _ = Cardinal.lift.{0, u} κ := (Cardinal.lift_uzero κ).symm
  obtain ⟨N, hEqv, hNcard⟩ :=
    exists_elementarilyEquivalent_card_eq bmiLang M₀ κ hκ hcard
  have hBN : N ⊨ bmiSentB := (elementarilyEquivalent_iff.mp hEqv bmiSentB).mp <|
    realize_bmiSentB.mpr fun x y z ↦ bComb_mul_mul_mul x y z
  have hMN : N ⊨ bmiSentM := (elementarilyEquivalent_iff.mp hEqv bmiSentM).mp <|
    realize_bmiSentM.mpr fun x ↦ mComb_mul x
  have hIN : N ⊨ bmiSentI := (elementarilyEquivalent_iff.mp hEqv bmiSentI).mp <|
    realize_bmiSentI.mpr fun x ↦ iComb_mul x
  have hNoYN : N ⊨ bmiSentNoY := (elementarilyEquivalent_iff.mp hEqv bmiSentNoY).mp <|
    realize_bmiSentNoY.mpr fun y hy ↦ ABMI.not_isYElement (0 : ℕ) y hy
  let instBMI : BMIAlgebra N :=
    { mul := bmiLangMul
      bComb := bmiLangConst .b
      mul_bComb := realize_bmiSentB.mp hBN
      mComb := bmiLangConst .m
      mul_mComb := realize_bmiSentM.mp hMN
      iComb := bmiLangConst .i
      mul_iComb := realize_bmiSentI.mp hIN }
  have hnotY : ¬ @HasYElement N instBMI.toMul :=
    fun ⟨y, hy⟩ ↦ realize_bmiSentNoY.mp hNoYN y hy
  exact ⟨N, instBMI, hNcard, hnotY⟩

end LowenheimSkolem

end CombinatoryLogic
