module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Algebra

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# General Base-`p` Ring of `p`-Adic Integers, Digits, Shift Map, and Haar Measure

Formalizes the ring $\mathbb{Z}_p$ for an arbitrary integer base $p \ge 2$ from Sections 6 and 7
of Maxwell C. Siegel, *The Hydra Map and Numen Formalisms for Collatz-Type Problems*
(`arXiv:2601.17030v4`), built directly on Mathlib's `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ`.

## Main declarations

- `PAdicBase`: the ring $\mathbb{Z}_p$ for an arbitrary integer base $p \ge 2$, wrapping
  `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` with its canonical profinite topology and Borel
  $\sigma$-algebra.
- `PAdicBase.toZModPow`, `PAdicBase.apprPow`, `PAdicBase.digit`, `PAdicBase.ofDigits`,
  `PAdicBase.digitsHomeomorph`: projections mod $p^n$, base-$p$ Hensel digits, and the
  homeomorphism $\mathbb{Z}_p \simeq_t (\mathbb{N} \to \mathrm{Fin}\, p)$.
- `PAdicBase.shift`: the $p$-adic shift map
  $\theta_p(\mathfrak{z}) = (\mathfrak{z} - [\mathfrak{z}]_p)/p$.
- `PAdicBase.cosetBall`: clopen balls $k + p^n \mathbb{Z}_p$.
- `PAdicBase.pAdicHaar`: the Haar probability measure on $\mathbb{Z}_p$, proved to satisfy
  `IsProbabilityMeasure`, `IsAddHaarMeasure`, cylinder volume $p^{-n}$, shift-invariance, and
  Borel's normal digit frequency theorem (`ae_tendsto_digitCount_div`).
- `PAdicBase.padicIntRingEquiv`: ring isomorphism
  $\mathbb{Z}_p \simeq+* \mathbb{Z}_p^{\mathrm{Mathlib}}$ when $p$ is prime.

## Source correspondence

- Section 6 (`Hydra_Map_Formalism.tex:1089-1207`, `1358-1375`): general base-$p$ ring
  $\mathbb{Z}_p$, projections $[\mathfrak{z}]_{p^n}$, Hensel digits, shift map $\theta_p$, and
  Haar-a.e. digit frequency $1/p$.
- Section 7 (`Hydra_Map_Formalism.tex:1594-1663`): compact-open balls $k + p^n \mathbb{Z}_p$ and
  the unique translation-invariant Haar probability measure on $\mathbb{Z}_p$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_17030

/-- The `p`-adic integer ring `ℤ_p` for an arbitrary integer base `p ≥ 2`, realized as a thin
wrapper around Mathlib's `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` so that its profinite topology
and Borel `σ`-algebra carry clean non-orphan instances. -/
@[ext]
structure PAdicBase (p : ℕ) where
  /-- Underlying element of Mathlib's `(p)`-adic completion of `ℤ`. -/
  val : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ

namespace PAdicBase

noncomputable section

/-- The principal ideal `(p)` in `ℤ`. -/
abbrev spanInt (p : ℕ) : Ideal ℤ :=
  Ideal.span {(p : ℤ)}

instance instZero (p : ℕ) : Zero (PAdicBase p) := ⟨⟨0⟩⟩
instance instOne (p : ℕ) : One (PAdicBase p) := ⟨⟨1⟩⟩
instance instAdd (p : ℕ) : Add (PAdicBase p) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg (p : ℕ) : Neg (PAdicBase p) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub (p : ℕ) : Sub (PAdicBase p) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instMul (p : ℕ) : Mul (PAdicBase p) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
instance instNatCast (p : ℕ) : NatCast (PAdicBase p) := ⟨fun n ↦ ⟨n⟩⟩
instance instIntCast (p : ℕ) : IntCast (PAdicBase p) := ⟨fun k ↦ ⟨k⟩⟩
instance instNSMul (p : ℕ) : SMul ℕ (PAdicBase p) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instZSMul (p : ℕ) : SMul ℤ (PAdicBase p) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instNPow (p : ℕ) : Pow (PAdicBase p) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩

lemma val_injective (p : ℕ) : Function.Injective (PAdicBase.val (p := p)) :=
  fun _ _ h ↦ PAdicBase.ext h

instance instCommRing (p : ℕ) : CommRing (PAdicBase p) :=
  (val_injective p).commRing PAdicBase.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
lemma val_zero (p : ℕ) : (0 : PAdicBase p).val = 0 := by rfl

@[simp]
lemma val_one (p : ℕ) : (1 : PAdicBase p).val = 1 := by rfl

@[simp]
lemma val_add {p : ℕ} (x y : PAdicBase p) : (x + y).val = x.val + y.val := by rfl

@[simp]
lemma val_sub {p : ℕ} (x y : PAdicBase p) : (x - y).val = x.val - y.val := by rfl

@[simp]
lemma val_neg {p : ℕ} (x : PAdicBase p) : (-x).val = -x.val := by rfl

@[simp]
lemma val_mul {p : ℕ} (x y : PAdicBase p) : (x * y).val = x.val * y.val := by rfl

@[simp]
lemma val_natCast (p n : ℕ) : (n : PAdicBase p).val = (n : AdicCompletion (spanInt p) ℤ) := by rfl

@[simp]
lemma val_intCast (p : ℕ) (k : ℤ) :
    (k : PAdicBase p).val = (k : AdicCompletion (spanInt p) ℤ) := by rfl

/-- Ring equivalence `ℤ ⧸ (p)^n ≃+* ZMod (p^n)`. -/
def quotPowEquivZMod (p n : ℕ) : (ℤ ⧸ spanInt p ^ n) ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (by
    rw [spanInt, Ideal.span_singleton_pow, Nat.cast_pow])).trans
    (Int.quotientSpanNatEquivZMod (p ^ n))

lemma quotPowEquivZMod_mk (p n : ℕ) (k : ℤ) :
    quotPowEquivZMod p n (Ideal.Quotient.mk (spanInt p ^ n) k) = (k : ZMod (p ^ n)) := by
  simp [quotPowEquivZMod]

/-- Canonical ring homomorphism `PAdicBase p →+* ZMod (p^n)` projecting modulo `p^n`. -/
def toZModPow (p n : ℕ) : PAdicBase p →+* ZMod (p ^ n) where
  toFun z := quotPowEquivZMod p n (AdicCompletion.evalₐ (spanInt p) n z.val)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

lemma toZModPow_intCast (p n : ℕ) (k : ℤ) :
    toZModPow p n (k : PAdicBase p) = (k : ZMod (p ^ n)) := by
  exact map_intCast (toZModPow p n) k

lemma toZModPow_natCast (p n k : ℕ) :
    toZModPow p n (k : PAdicBase p) = (k : ZMod (p ^ n)) := by
  exact map_natCast (toZModPow p n) k

/-- Extensionality for `PAdicBase p` via projections `toZModPow p n`. -/
lemma ext_toZModPow {p : ℕ} {x y : PAdicBase p}
    (h : ∀ n, toZModPow p n x = toZModPow p n y) : x = y := by
  apply PAdicBase.ext
  apply AdicCompletion.ext_evalₐ
  intro n
  exact (quotPowEquivZMod p n).injective (h n)

/-- Compatibility of `toZModPow` along `m ≤ n`. -/
lemma castHom_toZModPow {p m n : ℕ} (hmn : m ≤ n) (z : PAdicBase p) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (toZModPow p n z) = toZModPow p m z := by
  change ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
      (quotPowEquivZMod p n (AdicCompletion.evalₐ (spanInt p) n z.val)) =
    quotPowEquivZMod p m (AdicCompletion.evalₐ (spanInt p) m z.val)
  induction z.val using AdicCompletion.induction_on with | h c =>
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk,
    ← AdicCompletion.Ideal.mk_eq_mk (spanInt p) hmn c, quotPowEquivZMod_mk, quotPowEquivZMod_mk,
    map_intCast]

/-! ### Profinite Topology and Borel `σ`-Algebra -/

/-- Projection from `PAdicBase p` to the product `∀ n, ZMod (p^n)`. -/
def toZModPi (p : ℕ) (z : PAdicBase p) (n : ℕ) : ZMod (p ^ n) :=
  toZModPow p n z

instance instTopologicalSpace (p : ℕ) : TopologicalSpace (PAdicBase p) :=
  TopologicalSpace.induced (toZModPi p) (@Pi.topologicalSpace ℕ (fun n ↦ ZMod (p ^ n)) (fun _ ↦ ⊥))

lemma continuous_toZModPow (p n : ℕ) :
    @Continuous (PAdicBase p) (ZMod (p ^ n)) _ ⊥ (toZModPow p n) := by
  let _ : ∀ k, TopologicalSpace (ZMod (p ^ k)) := fun _ ↦ ⊥
  have h1 : Continuous (toZModPi p) := continuous_induced_dom
  exact (continuous_apply n).comp h1

lemma continuous_iff_toZModPow {α : Type*} [TopologicalSpace α] {p : ℕ} (f : α → PAdicBase p) :
    Continuous f ↔
      ∀ n, @Continuous α (ZMod (p ^ n)) _ ⊥ (fun a ↦ toZModPow p n (f a)) := by
  let _ : ∀ k, TopologicalSpace (ZMod (p ^ k)) := fun _ ↦ ⊥
  change @Continuous α (PAdicBase p) _
    (TopologicalSpace.induced (toZModPi p) Pi.topologicalSpace) f ↔ _
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

instance instT2Space (p : ℕ) : T2Space (PAdicBase p) := by
  let _ : ∀ n, TopologicalSpace (ZMod (p ^ n)) := fun _ ↦ ⊥
  have : ∀ n, DiscreteTopology (ZMod (p ^ n)) := fun _ ↦ ⟨rfl⟩
  have hinj : Function.Injective (toZModPi p) := fun x y h ↦
    ext_toZModPow fun n ↦ congr_fun h n
  exact T2Space.of_injective_continuous hinj continuous_induced_dom

instance instIsTopologicalRing (p : ℕ) : IsTopologicalRing (PAdicBase p) := by
  refine
    { continuous_add := ?_
      continuous_mul := ?_
      continuous_neg := ?_ }
  · rw [continuous_iff_toZModPow]
    intro n
    let _ : TopologicalSpace (ZMod (p ^ n)) := ⊥
    have : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
    have hcomp : (fun q : PAdicBase p × PAdicBase p ↦ toZModPow p n (q.1 + q.2)) =
        (fun a : ZMod (p ^ n) × ZMod (p ^ n) ↦ a.1 + a.2) ∘
          (fun q : PAdicBase p × PAdicBase p ↦ (toZModPow p n q.1, toZModPow p n q.2)) := by
      funext q; simp
    rw [hcomp]
    exact continuous_of_discreteTopology.comp
      (((continuous_toZModPow p n).comp continuous_fst).prodMk
        ((continuous_toZModPow p n).comp continuous_snd))
  · rw [continuous_iff_toZModPow]
    intro n
    let _ : TopologicalSpace (ZMod (p ^ n)) := ⊥
    have : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
    have hcomp : (fun q : PAdicBase p × PAdicBase p ↦ toZModPow p n (q.1 * q.2)) =
        (fun a : ZMod (p ^ n) × ZMod (p ^ n) ↦ a.1 * a.2) ∘
          (fun q : PAdicBase p × PAdicBase p ↦ (toZModPow p n q.1, toZModPow p n q.2)) := by
      funext q; simp
    rw [hcomp]
    exact continuous_of_discreteTopology.comp
      (((continuous_toZModPow p n).comp continuous_fst).prodMk
        ((continuous_toZModPow p n).comp continuous_snd))
  · rw [continuous_iff_toZModPow]
    intro n
    let _ : TopologicalSpace (ZMod (p ^ n)) := ⊥
    have : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
    have hcomp : (fun q : PAdicBase p ↦ toZModPow p n (-q)) =
        (fun a : ZMod (p ^ n) ↦ -a) ∘ toZModPow p n := by
      funext q; simp
    rw [hcomp]
    exact continuous_of_discreteTopology.comp (continuous_toZModPow p n)

instance instMeasurableSpace (p : ℕ) : MeasurableSpace (PAdicBase p) :=
  borel (PAdicBase p)

instance instBorelSpace (p : ℕ) : BorelSpace (PAdicBase p) :=
  ⟨rfl⟩

/-! ### Base-`p` Approximations, Digits, Homeomorphism with `ℕ → Fin p`, and Shift Map -/

private lemma p_pos {p : ℕ} (hp : 2 ≤ p) : 0 < p := by omega

private lemma p_pow_pos {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : 0 < p ^ n := pow_pos (p_pos hp) n

private lemma neZero_p_pow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : NeZero (p ^ n) :=
  ⟨Nat.ne_of_gt (p_pow_pos hp n)⟩

/-- Unique representative `[z]_{p^n} ∈ {0, ..., p^n - 1}` congruent to `z` mod `p^n`. -/
noncomputable def apprPow {p : ℕ} (n : ℕ) (z : PAdicBase p) : ℕ :=
  (toZModPow p n z).val

lemma apprPow_lt {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) : apprPow n z < p ^ n := by
  have : NeZero (p ^ n) := neZero_p_pow hp n
  exact ZMod.val_lt (toZModPow p n z)

@[simp]
lemma apprPow_zero {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) : apprPow 0 z = 0 := by
  have hlt := apprPow_lt hp 0 z
  rw [pow_zero] at hlt
  exact Nat.lt_one_iff.mp hlt

lemma apprPow_natCast {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    apprPow n (k : PAdicBase p) = k % p ^ n := by
  have : NeZero (p ^ n) := neZero_p_pow hp n
  rw [apprPow, toZModPow_natCast, ZMod.val_natCast]

@[simp]
lemma toZModPow_apprPow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    (apprPow n z : ZMod (p ^ n)) = toZModPow p n z := by
  have : NeZero (p ^ n) := neZero_p_pow hp n
  exact ZMod.natCast_zmod_val (toZModPow p n z)

lemma apprPow_mod_eq {p m n : ℕ} (hp : 2 ≤ p) (hmn : m ≤ n) (z : PAdicBase p) :
    apprPow n z % p ^ m = apprPow m z := by
  have : NeZero (p ^ m) := neZero_p_pow hp m
  have h1 := castHom_toZModPow hmn z
  rw [← toZModPow_apprPow hp n z, map_natCast] at h1
  have h2 := congr_arg ZMod.val h1
  rw [ZMod.val_natCast] at h2
  exact h2

/-- The `k`-th base-`p` Hensel digit of `z ∈ ℤ_p`. -/
noncomputable def digit {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (z : PAdicBase p) : Fin p :=
  ⟨apprPow (k + 1) z / p ^ k, by
    have hlt := apprPow_lt hp (k + 1) z
    rw [pow_succ] at hlt
    exact Nat.div_lt_of_lt_mul (by linarith)⟩

lemma apprPow_succ {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    apprPow (n + 1) z = apprPow n z + (digit hp n z).val * p ^ n := by
  have hmod : apprPow (n + 1) z % p ^ n = apprPow n z :=
    apprPow_mod_eq hp (Nat.le_succ n) z
  have hdiv := Nat.div_add_mod (apprPow (n + 1) z) (p ^ n)
  change apprPow (n + 1) z = apprPow n z + (apprPow (n + 1) z / p ^ n) * p ^ n
  rw [← hmod]
  linarith [mul_comm (p ^ n) (apprPow (n + 1) z / p ^ n)]

lemma apprPow_eq_sum {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    apprPow n z = ∑ k ∈ Finset.range n, (digit hp k z).val * p ^ k := by
  induction n with
  | zero => simp [apprPow_zero hp]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, apprPow_succ hp]

lemma apprPow_eq_of_digits_eq {p : ℕ} (hp : 2 ≤ p) {x y : PAdicBase p} {n : ℕ}
    (h : ∀ k < n, digit hp k x = digit hp k y) : apprPow n x = apprPow n y := by
  rw [apprPow_eq_sum hp n x, apprPow_eq_sum hp n y]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Finset.mem_range.mp hk)]

lemma ext_digit {p : ℕ} (hp : 2 ≤ p) {x y : PAdicBase p}
    (h : ∀ k, digit hp k x = digit hp k y) : x = y := by
  apply ext_toZModPow
  intro n
  rw [← toZModPow_apprPow hp n x, ← toZModPow_apprPow hp n y,
    apprPow_eq_of_digits_eq hp fun k _ ↦ h k]

/-- Partial sum `∑_{k=0}^{n-1} d_k p^k` in `ℤ` for a digit sequence `d : ℕ → Fin p`. -/
def partialSum {p : ℕ} (d : ℕ → Fin p) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (d k).val * p ^ k

lemma partialSum_lt {p : ℕ} (d : ℕ → Fin p) (n : ℕ) : partialSum d n < p ^ n := by
  induction n with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [partialSum, Finset.sum_range_succ, pow_succ]
    change partialSum d k + (d k).val * p ^ k < p ^ k * p
    have hp0 : 0 < p := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ d k))
    have hd : (d k).val + 1 ≤ p := (d k).isLt
    nlinarith [pow_pos hp0 k]

/-- Construct the `p`-adic integer with Hensel digit sequence `d : ℕ → Fin p`. -/
def ofDigits {p : ℕ} (d : ℕ → Fin p) : PAdicBase p :=
  ⟨AdicCompletion.mkₐ (spanInt p)
    (AdicCompletion.AdicCauchySequence.mk (spanInt p) ℤ (fun n ↦ (partialSum d n : ℤ)) fun n ↦ by
      rw [SModEq.sub_mem]
      change ((partialSum d n : ℤ) - (partialSum d (n + 1) : ℤ)) ∈
        (spanInt p ^ n • ⊤ : Submodule ℤ ℤ)
      have htop : (spanInt p ^ n • ⊤ : Submodule ℤ ℤ) = spanInt p ^ n := by simp
      rw [htop, spanInt, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨-((d n).val : ℤ), ?_⟩
      simp only [partialSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      ring)⟩

@[simp]
lemma toZModPow_ofDigits {p : ℕ} (d : ℕ → Fin p) (n : ℕ) :
    toZModPow p n (ofDigits d) = (partialSum d n : ZMod (p ^ n)) := by
  change quotPowEquivZMod p n
      (AdicCompletion.evalₐ (spanInt p) n (ofDigits d).val) = (partialSum d n : ZMod (p ^ n))
  rw [ofDigits, AdicCompletion.evalₐ_mkₐ]
  change quotPowEquivZMod p n (Ideal.Quotient.mk (spanInt p ^ n) (partialSum d n : ℤ)) = _
  rw [quotPowEquivZMod_mk, Int.cast_natCast]

@[simp]
lemma apprPow_ofDigits {p : ℕ} (hp : 2 ≤ p) (d : ℕ → Fin p) (n : ℕ) :
    apprPow n (ofDigits d) = partialSum d n := by
  have : NeZero (p ^ n) := neZero_p_pow hp n
  rw [apprPow, toZModPow_ofDigits, ZMod.val_natCast, Nat.mod_eq_of_lt (partialSum_lt d n)]

@[simp]
lemma digit_ofDigits {p : ℕ} (hp : 2 ≤ p) (d : ℕ → Fin p) (k : ℕ) :
    digit hp k (ofDigits d) = d k := by
  apply Fin.ext
  change apprPow (k + 1) (ofDigits d) / p ^ k = (d k).val
  rw [apprPow_ofDigits hp d (k + 1), partialSum, Finset.sum_range_succ]
  change (partialSum d k + (d k).val * p ^ k) / p ^ k = (d k).val
  rw [Nat.add_mul_div_right _ _ (p_pow_pos hp k),
    Nat.div_eq_of_lt (partialSum_lt d k), zero_add]

@[simp]
lemma ofDigits_digit {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) :
    ofDigits (fun k ↦ digit hp k z) = z := by
  apply ext_digit hp
  intro k
  exact digit_ofDigits hp _ k

lemma continuous_digit {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : Continuous (digit hp k) := by
  let _ : TopologicalSpace (ZMod (p ^ (k + 1))) := ⊥
  have : DiscreteTopology (ZMod (p ^ (k + 1))) := ⟨rfl⟩
  have hcomp : digit hp k =
      (fun a : ZMod (p ^ (k + 1)) ↦
        (⟨a.val / p ^ k, by
          have : NeZero (p ^ (k + 1)) := neZero_p_pow hp (k + 1)
          have hlt : a.val < p ^ k * p := by simpa [pow_succ] using ZMod.val_lt a
          exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin p)) ∘ toZModPow p (k + 1) := by
    funext z
    rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_toZModPow p (k + 1))

lemma continuous_ofDigits {p : ℕ} : Continuous (ofDigits (p := p)) := by
  rw [continuous_iff_toZModPow]
  intro n
  let _ : TopologicalSpace (ZMod (p ^ n)) := ⊥
  have : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  have hcomp : (fun d : ℕ → Fin p ↦ toZModPow p n (ofDigits d)) =
      (fun v : Fin n → Fin p ↦ ((∑ k : Fin n, (v k).val * p ^ k.val : ℕ) : ZMod (p ^ n))) ∘
        (fun d : ℕ → Fin p ↦ fun k : Fin n ↦ d k.val) := by
    funext d
    simp only [Function.comp_apply, toZModPow_ofDigits, partialSum]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ (d k).val * p ^ k) n).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_pi fun k ↦ continuous_apply k.val)

/-- Canonical homeomorphism `ℤ_p ≃ₜ (ℕ → Fin p)` via base-`p` Hensel digits. -/
noncomputable def digitsHomeomorph {p : ℕ} (hp : 2 ≤ p) : PAdicBase p ≃ₜ (ℕ → Fin p) where
  toFun z k := digit hp k z
  invFun := ofDigits
  left_inv := ofDigits_digit hp
  right_inv d := funext (digit_ofDigits hp d)
  continuous_toFun := continuous_pi (continuous_digit hp)
  continuous_invFun := continuous_ofDigits

@[simp]
lemma digitsHomeomorph_apply {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) (k : ℕ) :
    digitsHomeomorph hp z k = digit hp k z := by rfl

@[simp]
lemma digitsHomeomorph_symm_apply {p : ℕ} (hp : 2 ≤ p) (d : ℕ → Fin p) :
    (digitsHomeomorph hp).symm d = ofDigits d := by rfl

lemma compactSpace_of_two_le {p : ℕ} (hp : 2 ≤ p) : CompactSpace (PAdicBase p) :=
  (digitsHomeomorph hp).symm.compactSpace

lemma secondCountableTopology_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    SecondCountableTopology (PAdicBase p) :=
  (digitsHomeomorph hp).secondCountableTopology

/-! ### The `p`-Adic Shift Map `θ_p` -/

/-- The `p`-adic shift map `θ_p(z) = (z - [z]_p) / p` dropping the least-significant base-`p`
digit. -/
noncomputable def shift {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) : PAdicBase p :=
  ofDigits fun k ↦ digit hp (k + 1) z

@[simp]
lemma digit_shift {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) (k : ℕ) :
    digit hp k (shift hp z) = digit hp (k + 1) z :=
  digit_ofDigits hp _ k

lemma continuous_shift {p : ℕ} (hp : 2 ≤ p) : Continuous (shift hp) :=
  continuous_ofDigits.comp (continuous_pi fun k ↦ continuous_digit hp (k + 1))

lemma mul_p_add_digit_zero {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) :
    (p : PAdicBase p) * shift hp z + ((digit hp 0 z).val : PAdicBase p) = z := by
  apply ext_toZModPow
  intro n
  rw [map_add, map_mul, toZModPow_natCast, toZModPow_natCast,
    ← toZModPow_apprPow hp n (shift hp z), ← toZModPow_apprPow hp n z]
  cases n with
  | zero =>
    rw [pow_zero]
    exact Subsingleton.elim _ _
  | succ m =>
    have hsum : p * apprPow (m + 1) (shift hp z) + (digit hp 0 z).val =
        apprPow (m + 1) z + (digit hp (m + 1) z).val * p ^ (m + 1) := by
      rw [apprPow_eq_sum hp (m + 1) (shift hp z), apprPow_eq_sum hp (m + 1) z,
        Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [digit_shift, pow_zero, mul_one]
      have h1 : ∑ k ∈ Finset.range m, p * ((digit hp (k + 1) z).val * p ^ k) =
          ∑ k ∈ Finset.range m, (digit hp (k + 1) z).val * p ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ']
        ring
      rw [mul_add, Finset.mul_sum, h1, pow_succ']
      ring
    have hcast : ((p * apprPow (m + 1) (shift hp z) + (digit hp 0 z).val : ℕ) :
        ZMod (p ^ (m + 1))) =
        ((apprPow (m + 1) z + (digit hp (m + 1) z).val * p ^ (m + 1) : ℕ) :
        ZMod (p ^ (m + 1))) := congr_arg Nat.cast hsum
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast

lemma digit_mul_p_add_zero {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) (j : Fin p) :
    digit hp 0 ((p : PAdicBase p) * z + (j.val : PAdicBase p)) = j := by
  apply Fin.ext
  change apprPow 1 ((p : PAdicBase p) * z + (j.val : PAdicBase p)) / p ^ 0 = j.val
  have : NeZero (p ^ 1) := neZero_p_pow hp 1
  have hp1 : (p : ZMod (p ^ 1)) = 0 := by
    rw [show (p : ZMod (p ^ 1)) = ((p ^ 1 : ℕ) : ZMod (p ^ 1)) by simp]
    exact ZMod.natCast_self (p ^ 1)
  have hj1 : j.val < p ^ 1 := by simp [pow_one]
  rw [pow_zero, Nat.div_one, apprPow, map_add, map_mul, toZModPow_natCast, toZModPow_natCast,
    hp1, zero_mul, zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt hj1]

lemma apprPow_mul_p_add {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) (j : Fin p) (n : ℕ) :
    apprPow (n + 1) ((p : PAdicBase p) * z + (j.val : PAdicBase p)) =
      p * apprPow n z + j.val := by
  have : NeZero (p ^ (n + 1)) := neZero_p_pow hp (n + 1)
  have hlt : p * apprPow n z + j.val < p ^ (n + 1) := by
    rw [pow_succ']
    have hz := apprPow_lt hp n z
    have hj := j.isLt
    nlinarith
  have hmod : toZModPow p (n + 1) ((p : PAdicBase p) * z + (j.val : PAdicBase p)) =
      ((p * apprPow n z + j.val : ℕ) : ZMod (p ^ (n + 1))) := by
    rw [map_add, map_mul, toZModPow_natCast, toZModPow_natCast, Nat.cast_add, Nat.cast_mul]
    congr 1
    have hdiv : p ^ n ∣ apprPow (n + 1) z - apprPow n z := by
      rw [apprPow_succ hp, Nat.add_sub_cancel_left]
      exact dvd_mul_left _ _
    have hle : apprPow n z ≤ apprPow (n + 1) z := by
      rw [apprPow_succ hp]
      exact Nat.le_add_right _ _
    rcases hdiv with ⟨q, hq⟩
    have hEq : apprPow (n + 1) z = apprPow n z + p ^ n * q := by omega
    rw [← toZModPow_apprPow hp (n + 1) z, hEq, Nat.cast_add, Nat.cast_mul, mul_add]
    have hpq : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) *
        (q : ZMod (p ^ (n + 1))) = 0 := by
      have : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) =
          ((p ^ (n + 1) : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [pow_succ', Nat.cast_mul]
      rw [this, ZMod.natCast_self, zero_mul]
    rw [← mul_assoc, hpq, add_zero]
  rw [apprPow, hmod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma digit_mul_p_add_succ {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) (j : Fin p) (k : ℕ) :
    digit hp (k + 1) ((p : PAdicBase p) * z + (j.val : PAdicBase p)) = digit hp k z := by
  apply Fin.ext
  change apprPow (k + 2) ((p : PAdicBase p) * z + (j.val : PAdicBase p)) / p ^ (k + 1) =
    apprPow (k + 1) z / p ^ k
  rw [apprPow_mul_p_add hp z j (k + 1), pow_succ',
    ← Nat.div_div_eq_div_mul, Nat.mul_add_div (p_pos hp), Nat.div_eq_of_lt j.isLt, add_zero]

@[simp]
lemma shift_mul_p_add {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) (j : Fin p) :
    shift hp ((p : PAdicBase p) * z + (j.val : PAdicBase p)) = z := by
  apply ext_digit hp
  intro k
  rw [digit_shift, digit_mul_p_add_succ]

/-! ### Clopen Coset Balls and Haar Probability Measure -/

/-- The compact-open coset ball `k + p^n ℤ_p = {z ∈ ℤ_p | [z]_{p^n} = k % p^n}`. -/
def cosetBall {p : ℕ} (n k : ℕ) : Set (PAdicBase p) :=
  {z | apprPow n z = k % p ^ n}

lemma mem_cosetBall_iff {p : ℕ} (n k : ℕ) (z : PAdicBase p) :
    z ∈ cosetBall n k ↔ apprPow n z = k % p ^ n := by rfl

lemma mem_cosetBall_iff_toZModPow {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) (z : PAdicBase p) :
    z ∈ cosetBall n k ↔ toZModPow p n z = (k : ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := neZero_p_pow hp n
  rw [mem_cosetBall_iff, apprPow]
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val (toZModPow p n z), h, ZMod.natCast_mod]
  · intro h
    rw [h, ZMod.val_natCast]

lemma isClopen_cosetBall {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) : IsClopen (cosetBall (p := p) n k) := by
  let _ : TopologicalSpace (ZMod (p ^ n)) := ⊥
  have : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  have hpre : cosetBall (p := p) n k = toZModPow p n ⁻¹' {(k : ZMod (p ^ n))} := by
    ext z
    exact mem_cosetBall_iff_toZModPow hp n k z
  rw [hpre]
  exact (isClopen_discrete _).preimage (continuous_toZModPow p n)

lemma measurableSet_cosetBall {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    MeasurableSet (cosetBall (p := p) n k) :=
  (isClopen_cosetBall hp n k).isOpen.measurableSet

/-- Uniform probability measure on `Fin p`. -/
def uniformFinMeasure {p : ℕ} (_hp : 2 ≤ p) : MeasureTheory.Measure (Fin p) :=
  ((p : ENNReal)⁻¹) • MeasureTheory.Measure.count

instance instIsProbabilityMeasureUniformFin {p : ℕ} {hp : 2 ≤ p} :
    MeasureTheory.IsProbabilityMeasure (uniformFinMeasure hp) := by
  constructor
  rw [uniformFinMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hp0 : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (p_pos hp))
  have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  exact ENNReal.inv_mul_cancel hp0 hptop

lemma uniformFinMeasure_singleton {p : ℕ} (hp : 2 ≤ p) (j : Fin p) :
    uniformFinMeasure hp {j} = (p : ENNReal)⁻¹ := by
  rw [uniformFinMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.count_singleton, mul_one]

/-- Product uniform measure on `(ℕ → Fin p)`. -/
def digitProductMeasure {p : ℕ} (hp : 2 ≤ p) : MeasureTheory.Measure (ℕ → Fin p) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure hp)

instance instIsProbabilityMeasureDigitProduct {p : ℕ} {hp : 2 ≤ p} :
    MeasureTheory.IsProbabilityMeasure (digitProductMeasure hp) := by
  dsimp only [digitProductMeasure]
  infer_instance

/-- The normalized Haar probability measure on `PAdicBase p`, defined as the pushforward of the
i.i.d. uniform digit measure under `digitsHomeomorph.symm`. -/
def pAdicHaar {p : ℕ} (hp : 2 ≤ p) : MeasureTheory.Measure (PAdicBase p) :=
  (digitProductMeasure hp).map (digitsHomeomorph hp).symm

private lemma measurable_digitsHomeomorph {p : ℕ} (hp : 2 ≤ p) :
    Measurable (digitsHomeomorph hp) :=
  (digitsHomeomorph hp).continuous.measurable

private lemma measurable_digitsHomeomorph_symm {p : ℕ} (hp : 2 ≤ p) :
    Measurable (digitsHomeomorph hp).symm :=
  (digitsHomeomorph hp).symm.continuous.measurable

instance instIsProbabilityMeasurePAdicHaar {p : ℕ} {hp : 2 ≤ p} :
    MeasureTheory.IsProbabilityMeasure (pAdicHaar hp) := by
  constructor
  rw [pAdicHaar, MeasureTheory.Measure.map_apply (measurable_digitsHomeomorph_symm hp)
    MeasurableSet.univ, Set.preimage_univ, MeasureTheory.measure_univ]

lemma pAdicHaar_cosetBall {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    pAdicHaar hp (cosetBall n k) = ((p : ENNReal) ^ n)⁻¹ := by
  rw [pAdicHaar, MeasureTheory.Measure.map_apply (measurable_digitsHomeomorph_symm hp)
    (measurableSet_cosetBall hp n k)]
  let r : ℕ → Fin p := fun i ↦ digit hp i (k : PAdicBase p)
  let s : Finset ℕ := Finset.range n
  let S : Set (∀ _ : s, Fin p) := {fun i ↦ r i.1}
  have hpre : (digitsHomeomorph hp).symm ⁻¹' cosetBall n k =
      MeasureTheory.cylinder s S := by
    ext d
    simp only [Set.mem_preimage, mem_cosetBall_iff, digitsHomeomorph_symm_apply,
      MeasureTheory.mem_cylinder, S, Set.mem_singleton_iff, s]
    constructor
    · intro h
      funext ⟨i, hi⟩
      have hi' : i < n := Finset.mem_range.mp hi
      have heq : apprPow n (ofDigits d) = apprPow n (k : PAdicBase p) := by
        rw [h, apprPow_natCast hp]
      have hd : ∀ j < n, digit hp j (ofDigits d) = digit hp j (k : PAdicBase p) := by
        intro j hj
        have hmod := congr_arg (· % p ^ (j + 1)) heq
        rw [apprPow_mod_eq hp (Nat.succ_le_of_lt hj), apprPow_mod_eq hp (Nat.succ_le_of_lt hj)]
          at hmod
        apply Fin.ext
        change apprPow (j + 1) (ofDigits d) / p ^ j =
          apprPow (j + 1) (k : PAdicBase p) / p ^ j
        rw [hmod]
      simpa [r] using hd i hi'
    · intro h
      have hd : ∀ j < n, digit hp j (ofDigits d) = digit hp j (k : PAdicBase p) := by
        intro j hj
        have h1 := congr_fun h ⟨j, Finset.mem_range.mpr hj⟩
        simpa [r] using h1
      rw [apprPow_eq_of_digits_eq hp hd, apprPow_natCast hp]
  rw [hpre, digitProductMeasure,
    MeasureTheory.Measure.infinitePi_cylinder (μ := fun _ : ℕ ↦ uniformFinMeasure hp)
      (MeasurableSet.singleton _)]
  have hpi : MeasureTheory.Measure.pi (fun _ : s ↦ uniformFinMeasure hp) S =
      ∏ i : s, uniformFinMeasure hp {r i.1} := by
    have hS : S = Set.univ.pi fun i : s ↦ ({r i.1} : Set (Fin p)) := by
      ext f
      simp [S, funext_iff]
    rw [hS, MeasureTheory.Measure.pi_pi]
  rw [hpi]
  simp only [uniformFinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    s, Finset.card_range, ENNReal.inv_pow]

/-- Coset balls `k + p^n ℤ_p` generate the Borel `σ`-algebra of `PAdicBase p`. -/
lemma borel_eq_generateFrom_cosetBall {p : ℕ} (hp : 2 ≤ p) :
    (inferInstance : MeasurableSpace (PAdicBase p)) =
      MeasurableSpace.generateFrom {U : Set (PAdicBase p) | ∃ n k, U = cosetBall n k} := by
  apply le_antisymm
  · change MeasurableSpace.generateFrom {U : Set (PAdicBase p) | IsOpen U} ≤ _
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hcov : U = ⋃ (n : ℕ) (k : Fin (p ^ n))
        (_ : cosetBall n k.val ⊆ U), cosetBall n k.val := by
      ext z
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hz
        have hopen : IsOpen ((digitsHomeomorph hp).symm ⁻¹' U) :=
          hU.preimage (digitsHomeomorph hp).symm.continuous
        rw [isOpen_pi_iff] at hopen
        obtain ⟨I, u, hu, hIU⟩ := hopen (digitsHomeomorph hp z) (by simpa using hz)
        let n : ℕ := I.sup id + 1
        refine ⟨n, ⟨apprPow n z, apprPow_lt hp n z⟩, ?_, ?_⟩
        · intro w hw
          rw [mem_cosetBall_iff, Nat.mod_eq_of_lt (apprPow_lt hp n z)] at hw
          have hw' : digitsHomeomorph hp w ∈ Set.pi (I : Set ℕ) u := by
            intro i hi
            have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
            have hmod := congr_arg (· % p ^ (i + 1)) hw
            rw [apprPow_mod_eq hp (Nat.succ_le_of_lt hin),
              apprPow_mod_eq hp (Nat.succ_le_of_lt hin)] at hmod
            have hdig : digit hp i w = digit hp i z := by
              apply Fin.ext
              change apprPow (i + 1) w / p ^ i = apprPow (i + 1) z / p ^ i
              rw [hmod]
            simpa [hdig] using (hu i hi).2
          have hmem := hIU hw'
          simpa using hmem
        · rw [mem_cosetBall_iff, Nat.mod_eq_of_lt (apprPow_lt hp n z)]
      · rintro ⟨n, k, hsub, hz⟩
        exact hsub hz
    rw [hcov]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨n, k.val, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, k, rfl⟩
    exact measurableSet_cosetBall hp n k

lemma isPiSystem_cosetBall {p : ℕ} (hp : 2 ≤ p) :
    IsPiSystem ({U : Set (PAdicBase p) | ∃ n k, U = cosetBall n k} : Set (Set (PAdicBase p))) := by
  rintro _ ⟨n₁, k₁, rfl⟩ _ ⟨n₂, k₂, rfl⟩ ⟨z, hz₁, hz₂⟩
  rcases le_total n₁ n₂ with hle | hle
  · refine ⟨n₂, k₂, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, mem_cosetBall_iff, and_iff_right_iff_imp]
    intro hw₂
    have h1 : apprPow n₁ w = apprPow n₁ z := by
      rw [← apprPow_mod_eq hp hle w, ← apprPow_mod_eq hp hle z, hw₂, hz₂]
    exact h1.trans hz₁
  · refine ⟨n₁, k₁, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, mem_cosetBall_iff, and_iff_left_iff_imp]
    intro hw₁
    have h2 : apprPow n₂ w = apprPow n₂ z := by
      rw [← apprPow_mod_eq hp hle w, ← apprPow_mod_eq hp hle z, hw₁, hz₁]
    exact h2.trans hz₂

/-- Left-translation invariance of `pAdicHaar`: `pAdicHaar` is the unique Haar probability measure
on `PAdicBase p`. -/
instance instIsAddLeftInvariantPAdicHaar {p : ℕ} {hp : 2 ≤ p} :
    MeasureTheory.Measure.IsAddLeftInvariant (pAdicHaar hp) := by
  constructor
  intro a
  symm
  refine MeasureTheory.Measure.ext_of_generateFrom_of_iUnion
    (C := {U : Set (PAdicBase p) | ∃ n k, U = cosetBall n k})
    (B := fun _ : ℕ ↦ cosetBall 0 0)
    (borel_eq_generateFrom_cosetBall hp) (isPiSystem_cosetBall hp) ?_ ?_ ?_ ?_
  · ext z
    simp [cosetBall, apprPow_zero hp]
  · intro _
    exact ⟨0, 0, rfl⟩
  · intro _
    exact MeasureTheory.measure_ne_top _ _
  · rintro _ ⟨n, k, rfl⟩
    rw [MeasureTheory.Measure.map_apply (continuous_const_add a).measurable
      (measurableSet_cosetBall hp n k)]
    have : NeZero (p ^ n) := neZero_p_pow hp n
    let k' : ℕ := ((k : ZMod (p ^ n)) - toZModPow p n a).val
    have hpre : (a + ·) ⁻¹' cosetBall n k = cosetBall n k' := by
      ext z
      simp only [Set.mem_preimage, mem_cosetBall_iff_toZModPow hp, map_add, k',
        ZMod.natCast_zmod_val, eq_sub_iff_add_eq']
    rw [hpre, pAdicHaar_cosetBall, pAdicHaar_cosetBall]

instance instIsAddHaarMeasurePAdicHaar {p : ℕ} {hp : 2 ≤ p} :
    MeasureTheory.Measure.IsAddHaarMeasure (pAdicHaar hp) := by
  refine
    { lt_top_of_isCompact := fun _ _ ↦ MeasureTheory.measure_lt_top _ _
      open_pos := fun U hU hne ↦ ?_ }
  rcases hne with ⟨z, hz⟩
  have hopen : IsOpen ((digitsHomeomorph hp).symm ⁻¹' U) :=
    hU.preimage (digitsHomeomorph hp).symm.continuous
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, u, hu, hIU⟩ := hopen (digitsHomeomorph hp z) (by simpa using hz)
  let n : ℕ := I.sup id + 1
  have hsub : cosetBall n (apprPow n z) ⊆ U := by
    intro w hw
    rw [mem_cosetBall_iff, Nat.mod_eq_of_lt (apprPow_lt hp n z)] at hw
    have hw' : digitsHomeomorph hp w ∈ Set.pi (I : Set ℕ) u := by
      intro i hi
      have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have hmod := congr_arg (· % p ^ (i + 1)) hw
      rw [apprPow_mod_eq hp (Nat.succ_le_of_lt hin),
        apprPow_mod_eq hp (Nat.succ_le_of_lt hin)] at hmod
      have hdig : digit hp i w = digit hp i z := by
        apply Fin.ext
        change apprPow (i + 1) w / p ^ i = apprPow (i + 1) z / p ^ i
        rw [hmod]
      simpa [hdig] using (hu i hi).2
    simpa using hIU hw'
  have hpos : (0 : ENNReal) < pAdicHaar hp (cosetBall n (apprPow n z)) := by
    rw [pAdicHaar_cosetBall]
    exact ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))
  exact ne_of_gt (lt_of_lt_of_le hpos (MeasureTheory.measure_mono hsub))

/-- The shift map `θ_p` preserves the Haar probability measure `pAdicHaar`. -/
theorem measurePreserving_shift {p : ℕ} (hp : 2 ≤ p) :
    MeasureTheory.MeasurePreserving (shift hp) (pAdicHaar hp) (pAdicHaar hp) := by
  refine ⟨(continuous_shift hp).measurable, ?_⟩
  symm
  refine MeasureTheory.Measure.ext_of_generateFrom_of_iUnion
    (C := {U : Set (PAdicBase p) | ∃ n k, U = cosetBall n k})
    (B := fun _ : ℕ ↦ cosetBall 0 0)
    (borel_eq_generateFrom_cosetBall hp) (isPiSystem_cosetBall hp) ?_ ?_ ?_ ?_
  · ext z; simp [cosetBall, apprPow_zero hp]
  · intro _; exact ⟨0, 0, rfl⟩
  · intro _
    exact MeasureTheory.measure_ne_top _ _
  · rintro _ ⟨n, k, rfl⟩
    rw [MeasureTheory.Measure.map_apply (continuous_shift hp).measurable
      (measurableSet_cosetBall hp n k)]
    have hpre : shift hp ⁻¹' cosetBall n k =
        ⋃ j : Fin p, cosetBall (n + 1) (p * (k % p ^ n) + j.val) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, mem_cosetBall_iff]
      have hlt : ∀ j : Fin p, p * (k % p ^ n) + j.val < p ^ (n + 1) := fun j ↦ by
        rw [pow_succ']
        have h1 : k % p ^ n < p ^ n := Nat.mod_lt _ (p_pow_pos hp n)
        have h2 : j.val < p := j.isLt
        nlinarith
      have hdecomp : apprPow (n + 1) z =
          p * apprPow n (shift hp z) + (digit hp 0 z).val := by
        have h1 := apprPow_mul_p_add hp (shift hp z) (digit hp 0 z) n
        rw [mul_p_add_digit_zero hp z] at h1
        exact h1
      constructor
      · intro h
        refine ⟨digit hp 0 z, ?_⟩
        rw [hdecomp, h, Nat.mod_eq_of_lt (hlt _)]
      · rintro ⟨j, hj⟩
        rw [hdecomp, Nat.mod_eq_of_lt (hlt j)] at hj
        have hdiv := congr_arg (· / p) hj
        rw [Nat.mul_add_div (p_pos hp), Nat.mul_add_div (p_pos hp),
          Nat.div_eq_of_lt (digit hp 0 z).isLt, Nat.div_eq_of_lt j.isLt, add_zero, add_zero] at hdiv
        exact hdiv
    rw [hpre, MeasureTheory.measure_iUnion]
    · simp only [pAdicHaar_cosetBall, tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [pow_succ', ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (p_pos hp))))
        (Or.inl (ENNReal.natCast_ne_top p)), ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (p_pos hp)))
          (ENNReal.natCast_ne_top p), one_mul]
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hzi hzj
      rw [mem_cosetBall_iff] at hzi hzj
      have hlt : ∀ a : Fin p, p * (k % p ^ n) + a.val < p ^ (n + 1) := fun a ↦ by
        rw [pow_succ']
        have h1 : k % p ^ n < p ^ n := Nat.mod_lt _ (p_pow_pos hp n)
        have h2 : a.val < p := a.isLt
        nlinarith
      rw [Nat.mod_eq_of_lt (hlt i)] at hzi
      rw [Nat.mod_eq_of_lt (hlt j)] at hzj
      have heq : i.val = j.val := by omega
      exact hij (Fin.ext heq)
    · intro j
      exact measurableSet_cosetBall hp (n + 1) _

/-! ### Digit Counts and Borel's Normal Digit Frequency Theorem (SLLN) -/

/-- Number `#_j([z]_{p^m})` of occurrences of digit `j ∈ Fin p` among the first `m` base-`p`
digits of `z ∈ ℤ_p`. -/
noncomputable def digitCount {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) (m : ℕ) : ℕ :=
  (Finset.range m).filter (fun k ↦ digit hp k z = j) |>.card

lemma digitCount_eq_sum {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) (m : ℕ) :
    (digitCount hp j z m : ℝ) =
      ∑ k ∈ Finset.range m, if digit hp k z = j then (1 : ℝ) else 0 := by
  simp [digitCount, Finset.sum_boole]

/-- Strong Law of Large Numbers for base-`p` digits: for `pAdicHaar`-almost every `z ∈ ℤ_p`
and every digit `j ∈ Fin p`, `#_j([z]_{p^m}) / m → 1 / p` as `m → ∞`. -/
theorem ae_tendsto_digitCount_div {p : ℕ} (hp : 2 ≤ p) (j : Fin p) :
    ∀ᵐ z ∂(pAdicHaar hp),
      Filter.Tendsto (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ))
        Filter.atTop (nhds ((p : ℝ)⁻¹)) := by
  let f : Fin p → ℝ := fun a ↦ if a = j then 1 else 0
  let X : ℕ → (ℕ → Fin p) → ℝ := fun k d ↦ f (d k)
  have hf_meas : Measurable f :=
    Measurable.ite (MeasurableSet.singleton j) measurable_const measurable_const
  have hindep : ProbabilityTheory.iIndepFun X (digitProductMeasure hp) := by
    have hbase := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformFinMeasure hp)
    exact hbase.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hident : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0)
      (digitProductMeasure hp) (digitProductMeasure hp) := by
    intro k
    have hmap : ∀ i, (digitProductMeasure hp).map (fun d : ℕ → Fin p ↦ d i) =
        uniformFinMeasure hp :=
      fun i ↦ MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformFinMeasure hp) i
    refine ⟨(hf_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hf_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change MeasureTheory.Measure.map (f ∘ fun d : ℕ → Fin p ↦ d k) (digitProductMeasure hp) =
      MeasureTheory.Measure.map (f ∘ fun d : ℕ → Fin p ↦ d 0) (digitProductMeasure hp)
    rw [← MeasureTheory.Measure.map_map hf_meas (measurable_pi_apply k),
      ← MeasureTheory.Measure.map_map hf_meas (measurable_pi_apply 0), hmap k, hmap 0]
  have hint : MeasureTheory.Integrable (X 0) (digitProductMeasure hp) := by
    refine MeasureTheory.Integrable.of_bound
      (hf_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun d ↦ ?_)
    by_cases h : d 0 = j <;> simp [X, f, h]
  have hpair : Pairwise fun i k ↦
      ProbabilityTheory.IndepFun (X i) (X k) (digitProductMeasure hp) :=
    fun _ _ hik ↦ hindep.indepFun hik
  have hslln := ProbabilityTheory.strong_law_ae_real X hint hpair hident
  have hmean : ∫ d, X 0 d ∂(digitProductMeasure hp) = (p : ℝ)⁻¹ := by
    have h1 : ∫ d, X 0 d ∂(digitProductMeasure hp) =
        ∫ a, f a ∂(uniformFinMeasure hp) := by
      have hmap : (digitProductMeasure hp).map (fun d : ℕ → Fin p ↦ d 0) =
          uniformFinMeasure hp :=
        MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformFinMeasure hp) 0
      rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
        hf_meas.aestronglyMeasurable]
    rw [h1]
    have hind : f = Set.indicator ({j} : Set (Fin p)) 1 := by
      funext a; simp [f, Set.indicator]
    rw [hind, MeasureTheory.integral_indicator_one (MeasurableSet.singleton j),
      MeasureTheory.Measure.real_def, uniformFinMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [hmean] at hslln
  have hmp : MeasureTheory.MeasurePreserving (digitsHomeomorph hp).symm
      (digitProductMeasure hp) (pAdicHaar hp) :=
    ⟨measurable_digitsHomeomorph_symm hp, rfl⟩
  rw [← hmp.map_eq, MeasureTheory.ae_map_iff (measurable_digitsHomeomorph_symm hp).aemeasurable]
  · filter_upwards [hslln] with d hd
    have heq : (fun m : ℕ ↦ (digitCount hp j (ofDigits d) m : ℝ) / (m : ℝ)) =
        fun m : ℕ ↦ (∑ k ∈ Finset.range m, X k d) / (m : ℝ) := by
      funext m
      rw [digitCount_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [X, f, digit_ofDigits]
    simpa [digitsHomeomorph_symm_apply, heq] using hd
  · have hmeas_fn : ∀ m : ℕ,
        Measurable (fun z : PAdicBase p ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) := by
      intro m
      have hsum : (fun z : PAdicBase p ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) =
          fun z ↦ (∑ k ∈ Finset.range m, if digit hp k z = j then (1 : ℝ) else 0) / (m : ℝ) := by
        funext z; rw [digitCount_eq_sum]
      rw [hsum]
      exact (Finset.measurable_sum _ fun k _ ↦
        Measurable.ite ((MeasurableSet.singleton j).preimage (continuous_digit hp k).measurable)
          measurable_const measurable_const).div_const _
    have hset : {z : PAdicBase p | Filter.Tendsto
          (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) Filter.atTop (nhds ((p : ℝ)⁻¹))} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m),
          {z : PAdicBase p |
            |(digitCount hp j z m : ℝ) / (m : ℝ) - (p : ℝ)⁻¹| < ((k : ℝ) + 1)⁻¹} := by
      ext z
      simp only [Set.mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq, Set.mem_iInter,
        Set.mem_iUnion]
      constructor
      · intro h k
        exact h ((k : ℝ) + 1)⁻¹ (by positivity)
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        refine ⟨N, fun m hm ↦ (hN m hm).trans ?_⟩
        simpa [one_div] using hk
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt
      (continuous_abs.measurable.comp ((hmeas_fn m).sub measurable_const)) measurable_const

/-! ### Ring Equivalence with Mathlib's `ℤ_[p]` for Prime `p` -/

/-- When `p` is prime, `PAdicBase p` is canonically ring-isomorphic to Mathlib's `ℤ_[p]`. -/
def padicIntRingEquiv (p : ℕ) [Fact p.Prime] : PAdicBase p ≃+* ℤ_[p] :=
  let hcompat : ∀ m n (hmn : m ≤ n),
      (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))).comp (toZModPow p n) = toZModPow p m :=
    fun _ _ hmn ↦ RingHom.ext fun z ↦ castHom_toZModPow hmn z
  let invHom : ℤ_[p] →+* PAdicBase p :=
    { toFun z := ⟨AdicCompletion.liftRingHom (spanInt p)
        (fun n ↦ (quotPowEquivZMod p n).symm.toRingHom.comp (PadicInt.toZModPow n))
        (fun {m n} hmn ↦ by
          ext x
          have hcast := PadicInt.cast_toZModPow m n hmn x
          have : NeZero (p ^ n) := ⟨pow_ne_zero n (Nat.Prime.ne_zero Fact.out)⟩
          obtain ⟨a, ha⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n x)
          have h1 : ((quotPowEquivZMod p n).symm (PadicInt.toZModPow n x)) =
              Ideal.Quotient.mk (spanInt p ^ n) a := by
            apply (quotPowEquivZMod p n).injective
            rw [RingEquiv.apply_symm_apply, quotPowEquivZMod_mk, ha]
          have h2 : PadicInt.toZModPow m x = (a : ZMod (p ^ m)) := by
            rw [← hcast, ← ha]
            exact map_intCast (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))) a
          simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe]
          rw [h1]
          apply (quotPowEquivZMod p m).injective
          rw [RingEquiv.apply_symm_apply, h2]
          change quotPowEquivZMod p m (Ideal.Quotient.mk (spanInt p ^ m) a) = (a : ZMod (p ^ m))
          exact quotPowEquivZMod_mk p m a) z⟩
      map_one' := by
        apply PAdicBase.ext
        exact map_one _
      map_mul' x y := by
        apply PAdicBase.ext
        exact map_mul _ x y
      map_zero' := by
        apply PAdicBase.ext
        exact map_zero _
      map_add' x y := by
        apply PAdicBase.ext
        exact map_add _ x y }
  RingEquiv.ofRingHom
    (PadicInt.lift (f := fun n ↦ toZModPow p n) hcompat)
    invHom
    (RingHom.ext fun z ↦ by
      rw [← PadicInt.ext_of_toZModPow]
      intro n
      have hspec := congr_arg (fun g : PAdicBase p →+* ZMod (p ^ n) ↦ g (invHom z))
        (PadicInt.lift_spec (f := fun k ↦ toZModPow p k) hcompat n)
      simp only [RingHom.coe_comp, RingHom.id_apply, Function.comp_apply] at hspec ⊢
      rw [hspec]
      change quotPowEquivZMod p n (AdicCompletion.evalₐ (spanInt p) n
        (AdicCompletion.liftRingHom (spanInt p) _ _ z)) = PadicInt.toZModPow n z
      rw [AdicCompletion.evalₐ_liftRingHom]
      simp)
    (RingHom.ext fun z ↦ by
      apply ext_toZModPow
      intro n
      have hspec := congr_arg (fun g : PAdicBase p →+* ZMod (p ^ n) ↦ g z)
        (PadicInt.lift_spec (f := fun k ↦ toZModPow p k) hcompat n)
      simp only [RingHom.coe_comp, RingHom.id_apply, Function.comp_apply] at hspec ⊢
      change quotPowEquivZMod p n (AdicCompletion.evalₐ (spanInt p) n
        (AdicCompletion.liftRingHom (spanInt p) _ _ _)) = toZModPow p n z
      rw [AdicCompletion.evalₐ_liftRingHom]
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, RingEquiv.apply_symm_apply]
      exact hspec)

end

end PAdicBase

end Papers.arxiv_2601_17030
