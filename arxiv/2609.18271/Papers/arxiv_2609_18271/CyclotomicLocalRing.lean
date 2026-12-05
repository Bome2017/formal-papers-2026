module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primitive Roots of Unity, Sign-Extended $q$-Brackets, and Cyclotomic Local Rings

Formalization of $q_N = e^{2 \pi i / N}$, the sign-extended $q$-bracket $\langle a \rangle_q$,
the cyclotomic subring $\mathbb{Z}[q_p] \subset \mathbb{C}$, and its localization
$\mathcal{O}_p = \mathbb{Z}[q_p]_{(1 - q_p)} \subset \mathbb{C}$ with
$\mathcal{O}_p / (1 - q_p) \simeq \mathbb{Z}/p\mathbb{Z}$, from Sections 1, 4.1, and 4.2 of
Henrik Bachmann, *A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`).

## Main declarations

- `qRoot`, `qBracket`: primitive $N$-th root of unity and sign-extended $q$-integer.
- `cyclotomicSubring`, `oneSubQGen`, `oneSubQIdeal`, `cyclotomicSubringToZMod`: $\mathbb{Z}[q_p]$
  and reduction modulo $(1 - q_p)$.
- `cyclotomicLocalRing`, `isLocalization_cyclotomicLocalRing`, `cyclotomicLocalToZMod`,
  `cyclotomicResidueEquiv`, `cyclotomicMod`: $\mathcal{O}_p = \mathbb{Z}[q_p]_{(1 - q_p)}$,
  the residue field isomorphism $\mathcal{O}_p / (1 - q_p) \simeq \mathbb{Z}/p\mathbb{Z}$, and
  the totalized reduction API on $\mathbb{C}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### Primitive roots of unity and sign-extended $q$-brackets -/

/-- The primitive $N$-th root of unity $q_N = e^{2 \pi i / N} \in \mathbb{C}$. -/
noncomputable def qRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional equation for `qRoot`. -/
theorem qRoot_def (N : ℕ) : qRoot N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
  unfold qRoot; rfl

/-- For `N ≠ 0`, `qRoot N` is a primitive `N`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_qRoot {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (qRoot N) N := by
  rw [qRoot_def]; exact Complex.isPrimitiveRoot_exp N hN

/-- For `N ≠ 0`, `(qRoot N) ^ N = 1`. -/
theorem qRoot_pow_self {N : ℕ} (hN : N ≠ 0) : qRoot N ^ N = 1 :=
  (isPrimitiveRoot_qRoot hN).pow_eq_one

/-- For `N ≥ 2`, `qRoot N ≠ 1`. -/
theorem qRoot_ne_one {N : ℕ} (hN : 2 ≤ N) : qRoot N ≠ 1 :=
  (isPrimitiveRoot_qRoot (by omega)).ne_one (by omega)

/-- `qRoot N` is nonzero. -/
theorem qRoot_ne_zero (N : ℕ) : qRoot N ≠ 0 := by rw [qRoot_def]; exact Complex.exp_ne_zero _

/-- At the primitive $N$-th root of unity (`N ≥ 2`), $[N]_{q_N} = 0$. -/
theorem qInt_qRoot_self {N : ℕ} (hN : 2 ≤ N) : QAnalogue.qInt (qRoot N) N = 0 := by
  have h1 := QAnalogue.one_sub_mul_qInt (qRoot N) N
  rw [qRoot_pow_self (by omega), sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (qRoot_ne_one hN).symm)

/-- If `N ∣ n` and `N ≥ 2`, then $[n]_{q_N} = 0$. -/
theorem qInt_qRoot_eq_zero_of_dvd {N n : ℕ} (hN : 2 ≤ N) (h : N ∣ n) :
    QAnalogue.qInt (qRoot N) n = 0 := by
  have hdvd := QAnalogue.qInt_dvd_of_dvd (qRoot N) h
  rw [qInt_qRoot_self hN] at hdvd; exact zero_dvd_iff.mp hdvd

/-- For `1 ≤ n < N`, the $q$-integer $[n]_{q_N}$ is nonzero. -/
theorem qInt_qRoot_ne_zero {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    QAnalogue.qInt (qRoot N) n ≠ 0 := fun h ↦ by
  have h1 := QAnalogue.one_sub_mul_qInt (qRoot N) n
  rw [h, mul_zero] at h1
  exact (isPrimitiveRoot_qRoot (by omega)).pow_ne_one_of_pos_of_lt (by omega) hnN
    (sub_eq_zero.mp h1.symm).symm

/-- Sign-extended $q$-integer $\langle a \rangle_q$: $[a]_q$ for $a \ge 0$, $-[-a]_q$ for
$a < 0$. -/
def qBracket {A : Type*} [Ring A] (q : A) (a : ℤ) : A :=
  if 0 ≤ a then QAnalogue.qInt q a.toNat else -QAnalogue.qInt q (-a).toNat

/-- Definitional equation for `qBracket`. -/
theorem qBracket_def {A : Type*} [Ring A] (q : A) (a : ℤ) :
    qBracket q a = if 0 ≤ a then QAnalogue.qInt q a.toNat else -QAnalogue.qInt q (-a).toNat := by
  unfold qBracket; rfl

/-- $\langle 0 \rangle_q = 0$. -/
@[simp] theorem qBracket_zero {A : Type*} [Ring A] (q : A) : qBracket q 0 = 0 := by
  simp [qBracket_def]

/-- For a natural number `n`, $\langle n \rangle_q = [n]_q$. -/
@[simp] theorem qBracket_natCast {A : Type*} [Ring A] (q : A) (n : ℕ) :
    qBracket q (n : ℤ) = QAnalogue.qInt q n := by simp [qBracket_def]

/-- Sign anti-symmetry $\langle -a \rangle_q = -\langle a \rangle_q$. -/
@[simp] theorem qBracket_neg {A : Type*} [Ring A] (q : A) (a : ℤ) :
    qBracket q (-a) = -qBracket q a := by
  rw [qBracket_def, qBracket_def]
  split_ifs with h1 h2 h2
  · have ha : a = 0 := by omega
    subst ha; simp
  · rw [neg_neg]
  · rw [neg_neg]
  · omega

/-- At $q = 1$, $\langle a \rangle_1 = a$. -/
@[simp] theorem qBracket_one_left {A : Type*} [Ring A] (a : ℤ) : qBracket (1 : A) a = (a : A) := by
  rw [qBracket_def]
  split_ifs with h
  · rw [QAnalogue.qInt_one_left, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [QAnalogue.qInt_one_left, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      Int.cast_neg, neg_neg]

/-- Any ring homomorphism preserves `qBracket`. -/
theorem map_qBracket {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (q : A) (a : ℤ) :
    f (qBracket q a) = qBracket (f q) a := by
  rw [qBracket_def, qBracket_def]
  split_ifs
  · exact QAnalogue.map_qInt f q a.toNat
  · rw [map_neg, QAnalogue.map_qInt]

/-- For `1 ≤ |a| < N`, $\langle a \rangle_{q_N} \neq 0$. -/
theorem qBracket_qRoot_ne_zero {N : ℕ} {a : ℤ} (ha1 : 1 ≤ a.natAbs) (haN : a.natAbs < N) :
    qBracket (qRoot N) a ≠ 0 := by
  rw [qBracket_def]
  split_ifs with h
  · rw [show a.toNat = a.natAbs by omega]; exact qInt_qRoot_ne_zero ha1 haN
  · rw [show (-a).toNat = a.natAbs by omega, neg_ne_zero]; exact qInt_qRoot_ne_zero ha1 haN

/-- If `N ∣ a` (in `ℤ`) and `N ≥ 2`, then $\langle a \rangle_{q_N} = 0$. -/
theorem qBracket_qRoot_eq_zero_of_dvd {N : ℕ} {a : ℤ} (h : (N : ℤ) ∣ a) (hN : 2 ≤ N) :
    qBracket (qRoot N) a = 0 := by
  have hdvd : N ∣ a.natAbs := Int.natCast_dvd.mp h
  rw [qBracket_def]
  split_ifs with ha
  · rw [show a.toNat = a.natAbs by omega]; exact qInt_qRoot_eq_zero_of_dvd hN hdvd
  · rw [show (-a).toNat = a.natAbs by omega, qInt_qRoot_eq_zero_of_dvd hN hdvd, neg_zero]

/-! ### The cyclotomic subring $\mathbb{Z}[q_p]$ and reduction modulo $(1 - q_p)$ -/

/-- The cyclotomic subring $\mathbb{Z}[q_p] \subset \mathbb{C}$. -/
noncomputable def cyclotomicSubring (p : ℕ) : Subring ℂ :=
  (Algebra.adjoin ℤ ({qRoot p} : Set ℂ)).toSubring

/-- Definitional equation for `cyclotomicSubring`. -/
theorem cyclotomicSubring_def (p : ℕ) :
    cyclotomicSubring p = (Algebra.adjoin ℤ ({qRoot p} : Set ℂ)).toSubring := by
  unfold cyclotomicSubring; rfl

/-- `z ∈ cyclotomicSubring p` iff `z = f(q_p)` for some `f : Polynomial ℤ`. -/
theorem mem_cyclotomicSubring_iff {p : ℕ} {z : ℂ} :
    z ∈ cyclotomicSubring p ↔ ∃ f : Polynomial ℤ, Polynomial.aeval (qRoot p) f = z := by
  rw [cyclotomicSubring_def]
  change z ∈ Algebra.adjoin ℤ ({qRoot p} : Set ℂ) ↔ _
  rw [Algebra.adjoin_singleton_eq_range_aeval]; rfl

/-- `qRoot p` belongs to `cyclotomicSubring p`. -/
theorem qRoot_mem_cyclotomicSubring (p : ℕ) : qRoot p ∈ cyclotomicSubring p :=
  mem_cyclotomicSubring_iff.mpr ⟨Polynomial.X, Polynomial.aeval_X _⟩

/-- `1 - qRoot p` belongs to `cyclotomicSubring p`. -/
theorem one_sub_qRoot_mem_cyclotomicSubring (p : ℕ) : 1 - qRoot p ∈ cyclotomicSubring p :=
  (cyclotomicSubring p).sub_mem (cyclotomicSubring p).one_mem (qRoot_mem_cyclotomicSubring p)

/-- The generator $1 - q_p$ viewed as an element of `cyclotomicSubring p`. -/
noncomputable def oneSubQGen (p : ℕ) : cyclotomicSubring p :=
  ⟨1 - qRoot p, one_sub_qRoot_mem_cyclotomicSubring p⟩

/-- Definitional equation for `oneSubQGen`. -/
theorem oneSubQGen_def (p : ℕ) :
    oneSubQGen p = ⟨1 - qRoot p, one_sub_qRoot_mem_cyclotomicSubring p⟩ := by
  unfold oneSubQGen; rfl

/-- Coercion of `oneSubQGen p` to `ℂ`. -/
@[simp] theorem coe_oneSubQGen (p : ℕ) : (oneSubQGen p : ℂ) = 1 - qRoot p := by
  unfold oneSubQGen; rfl

/-- The principal ideal $(1 - q_p) \subset \mathbb{Z}[q_p]$. -/
noncomputable def oneSubQIdeal (p : ℕ) : Ideal (cyclotomicSubring p) := Ideal.span {oneSubQGen p}

/-- Definitional equation for `oneSubQIdeal`. -/
theorem oneSubQIdeal_def (p : ℕ) : oneSubQIdeal p = Ideal.span {oneSubQGen p} := by
  unfold oneSubQIdeal; rfl

private noncomputable def aevalCyclotomicHom (p : ℕ) : Polynomial ℤ →+* cyclotomicSubring p :=
  (Polynomial.aeval (qRoot p)).toRingHom.codRestrict (cyclotomicSubring p)
    (fun f ↦ mem_cyclotomicSubring_iff.mpr ⟨f, rfl⟩)

private lemma aevalCyclotomicHom_surjective (p : ℕ) :
    Function.Surjective (aevalCyclotomicHom p) := fun ⟨_, hz⟩ ↦ by
  rcases mem_cyclotomicSubring_iff.mp hz with ⟨f, hf⟩; exact ⟨f, Subtype.ext hf⟩

private noncomputable def evalOneZModHom (p : ℕ) : Polynomial ℤ →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp (Polynomial.evalRingHom 1)

private lemma qInt_qRoot_mem_cyclotomicSubring (p n : ℕ) :
    QAnalogue.qInt (qRoot p) n ∈ cyclotomicSubring p := by
  rw [QAnalogue.qInt_def]
  exact (cyclotomicSubring p).sum_mem fun i _ ↦
    (cyclotomicSubring p).pow_mem (qRoot_mem_cyclotomicSubring p) i

private lemma cyclotomic_dvd_of_aeval_qRoot_eq_zero (p : ℕ) [Fact p.Prime] {f : Polynomial ℤ}
    (hf : Polynomial.aeval (qRoot p) f = 0) : Polynomial.cyclotomic p ℤ ∣ f := by
  have hp : p.Prime := Fact.out
  have hmin : minpoly ℚ (qRoot p) = Polynomial.cyclotomic p ℚ :=
    ((isPrimitiveRoot_qRoot hp.ne_zero).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
  have hdvdQ : (Polynomial.cyclotomic p ℤ).map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_cyclotomic, ← hmin]
    exact minpoly.dvd ℚ (qRoot p) (by rw [Polynomial.aeval_map_algebraMap]; exact hf)
  exact ((Polynomial.cyclotomic.monic p ℤ).isPrimitive.dvd_iff_fraction_map_dvd_fraction_map
    ℚ).mpr hdvdQ

private lemma evalOneZMod_eq_zero_of_mem_ker (p : ℕ) [Fact p.Prime] :
    ∀ f ∈ RingHom.ker (aevalCyclotomicHom p), evalOneZModHom p f = 0 := by
  intro f hf
  have hp : p.Prime := Fact.out
  rcases cyclotomic_dvd_of_aeval_qRoot_eq_zero p (congrArg Subtype.val hf) with ⟨g, rfl⟩
  have hcyc : (Polynomial.cyclotomic p ℤ).eval 1 = (p : ℤ) := by
    rw [Polynomial.cyclotomic_prime ℤ p, ← Polynomial.coe_evalRingHom, map_sum]; simp
  change (((Polynomial.cyclotomic p ℤ * g).eval 1 : ℤ) : ZMod p) = 0
  rw [Polynomial.eval_mul, hcyc, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

section CyclotomicRingPrime

variable (p : ℕ) [Fact p.Prime]

/-- Canonical reduction homomorphism $\mathbb{Z}[q_p] \to \mathbb{Z}/p\mathbb{Z}$ sending
$q_p \mapsto 1$. -/
noncomputable def cyclotomicSubringToZMod : cyclotomicSubring p →+* ZMod p :=
  (Ideal.Quotient.lift (RingHom.ker (aevalCyclotomicHom p)) (evalOneZModHom p)
    (evalOneZMod_eq_zero_of_mem_ker p)).comp
    (RingHom.quotientKerEquivOfSurjective (aevalCyclotomicHom_surjective p)).symm.toRingHom

/-- Action of `cyclotomicSubringToZMod p` on polynomial evaluations `f(q_p)`. -/
theorem cyclotomicSubringToZMod_aeval (f : Polynomial ℤ)
    (hf : Polynomial.aeval (qRoot p) f ∈ cyclotomicSubring p) :
    cyclotomicSubringToZMod p ⟨Polynomial.aeval (qRoot p) f, hf⟩ = ((f.eval 1 : ℤ) : ZMod p) := by
  have hsymm :
      (RingHom.quotientKerEquivOfSurjective (aevalCyclotomicHom_surjective p)).symm
        (aevalCyclotomicHom p f) =
      Ideal.Quotient.mk (RingHom.ker (aevalCyclotomicHom p)) f :=
    (RingHom.quotientKerEquivOfSurjective (aevalCyclotomicHom_surjective p)).injective (by simp)
  rw [show (⟨Polynomial.aeval (qRoot p) f, hf⟩ : cyclotomicSubring p) = aevalCyclotomicHom p f
    from Subtype.ext rfl, cyclotomicSubringToZMod, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, hsymm, Ideal.Quotient.lift_mk]; rfl

/-- `cyclotomicSubringToZMod p` sends `q_p` to `1`. -/
@[simp] theorem cyclotomicSubringToZMod_qRoot :
    cyclotomicSubringToZMod p ⟨qRoot p, qRoot_mem_cyclotomicSubring p⟩ = 1 := by
  simpa using cyclotomicSubringToZMod_aeval p Polynomial.X
    (by rw [Polynomial.aeval_X]; exact qRoot_mem_cyclotomicSubring p)

/-- `cyclotomicSubringToZMod p` kills `1 - q_p`. -/
@[simp] theorem cyclotomicSubringToZMod_oneSubQGen :
    cyclotomicSubringToZMod p (oneSubQGen p) = 0 := by
  rw [show oneSubQGen p = (1 : cyclotomicSubring p) - ⟨qRoot p, qRoot_mem_cyclotomicSubring p⟩
    from Subtype.ext (by simp), map_sub, map_one, cyclotomicSubringToZMod_qRoot, sub_self]

/-- `cyclotomicSubringToZMod p` is surjective onto `ZMod p`. -/
theorem cyclotomicSubringToZMod_surjective :
    Function.Surjective (cyclotomicSubringToZMod p) := fun y ↦ by
  rcases ZMod.intCast_surjective y with ⟨n, rfl⟩
  exact ⟨(n : cyclotomicSubring p), map_intCast (cyclotomicSubringToZMod p) n⟩

private lemma natCast_prime_mem_oneSubQIdeal : (p : cyclotomicSubring p) ∈ oneSubQIdeal p := by
  have hp : p.Prime := Fact.out
  let s : cyclotomicSubring p :=
    ⟨∑ j ∈ Finset.range p, QAnalogue.qInt (qRoot p) j,
      (cyclotomicSubring p).sum_mem fun j _ ↦ qInt_qRoot_mem_cyclotomicSubring p j⟩
  have hmul : (p : cyclotomicSubring p) = oneSubQGen p * s := by
    apply Subtype.ext
    rw [Subring.coe_natCast, Subring.coe_mul, coe_oneSubQGen, Finset.mul_sum]
    have hq0 : ∑ j ∈ Finset.range p, qRoot p ^ j = 0 := by
      simpa [QAnalogue.qInt_def] using qInt_qRoot_self hp.two_le
    calc (p : ℂ) = (∑ _j ∈ Finset.range p, (1 : ℂ)) - ∑ j ∈ Finset.range p, qRoot p ^ j := by
          simp [hq0]
      _ = ∑ j ∈ Finset.range p, (1 - qRoot p ^ j) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ j ∈ Finset.range p, (1 - qRoot p) * QAnalogue.qInt (qRoot p) j :=
        Finset.sum_congr rfl fun j _ ↦ (QAnalogue.one_sub_mul_qInt (qRoot p) j).symm
  rw [oneSubQIdeal_def, Ideal.mem_span_singleton, hmul]; exact dvd_mul_right _ _

/-- The kernel of `cyclotomicSubringToZMod p` is the principal ideal `(1 - q_p)`. -/
theorem ker_cyclotomicSubringToZMod :
    RingHom.ker (cyclotomicSubringToZMod p) = oneSubQIdeal p := by
  apply le_antisymm
  · intro x hx
    rcases aevalCyclotomicHom_surjective p x with ⟨f, rfl⟩
    have h0 : ((f.eval 1 : ℤ) : ZMod p) = 0 := by
      rw [← cyclotomicSubringToZMod_aeval p f (aevalCyclotomicHom p f).2]; exact hx
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval 1) p).mp h0 with ⟨k, hk⟩
    rcases Polynomial.dvd_iff_isRoot.mpr
      (show (f - Polynomial.C (f.eval 1)).IsRoot 1 by simp [Polynomial.IsRoot]) with ⟨g, hg⟩
    rw [map_one] at hg
    have hf_eq : f = Polynomial.C (f.eval 1) + (Polynomial.X - 1) * g := by linear_combination hg
    have hx_eq : aevalCyclotomicHom p f = (p : cyclotomicSubring p) * (k : cyclotomicSubring p) +
        oneSubQGen p * (-aevalCyclotomicHom p g) := by
      apply Subtype.ext
      rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_neg,
        Subring.coe_natCast, Subring.coe_intCast, coe_oneSubQGen]
      change Polynomial.aeval (qRoot p) f =
        (p : ℂ) * (k : ℂ) + (1 - qRoot p) * -(Polynomial.aeval (qRoot p) g)
      rw [hf_eq, map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
        eq_intCast, hk, Int.cast_mul, Int.cast_natCast]; ring
    rw [hx_eq]
    refine (oneSubQIdeal p).add_mem
      ((oneSubQIdeal p).mul_mem_right _ (natCast_prime_mem_oneSubQIdeal p)) ?_
    rw [oneSubQIdeal_def, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
  · rw [oneSubQIdeal_def, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact cyclotomicSubringToZMod_oneSubQGen p

/-- The ideal `(1 - q_p)` is maximal in $\mathbb{Z}[q_p]$. -/
instance oneSubQIdeal_isMaximal : (oneSubQIdeal p).IsMaximal := by
  rw [← ker_cyclotomicSubringToZMod p]
  exact RingHom.ker_isMaximal_of_surjective _ (cyclotomicSubringToZMod_surjective p)

/-- The ideal `(1 - q_p)` is prime in $\mathbb{Z}[q_p]$. -/
instance oneSubQIdeal_isPrime : (oneSubQIdeal p).IsPrime := (oneSubQIdeal_isMaximal p).isPrime

/-! ### The localization $\mathcal{O}_p = \mathbb{Z}[q_p]_{(1 - q_p)} \subset \mathbb{C}$ -/

/-- The local ring $\mathcal{O}_p = \mathbb{Z}[q_p]_{(1 - q_p)} \subset \mathbb{C}$. -/
noncomputable def cyclotomicLocalRing : Subring ℂ where
  carrier := {z : ℂ | ∃ a b : cyclotomicSubring p,
    cyclotomicSubringToZMod p b ≠ 0 ∧ (b : ℂ) * z = (a : ℂ)}
  mul_mem' := fun {_ y} ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
    ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
      push_cast; linear_combination (b₂ : ℂ) * y * h₁ + (a₁ : ℂ) * h₂⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
    ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
      push_cast; linear_combination (b₂ : ℂ) * h₁ + (b₁ : ℂ) * h₂⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := fun ⟨a, b, hb, h⟩ ↦ ⟨-a, b, hb, by push_cast; linear_combination -h⟩

end CyclotomicRingPrime

/-- Membership characterization for `cyclotomicLocalRing p`. -/
theorem mem_cyclotomicLocalRing_iff {p : ℕ} [Fact p.Prime] {z : ℂ} :
    z ∈ cyclotomicLocalRing p ↔
      ∃ a b : cyclotomicSubring p, cyclotomicSubringToZMod p b ≠ 0 ∧ (b : ℂ) * z = (a : ℂ) := by
  unfold cyclotomicLocalRing; rfl

section CyclotomicLocalExplicit

variable (p : ℕ) [Fact p.Prime]

/-- `cyclotomicSubring p` is a subring of `cyclotomicLocalRing p`. -/
theorem cyclotomicSubring_le_cyclotomicLocalRing : cyclotomicSubring p ≤ cyclotomicLocalRing p :=
  fun z hz ↦ mem_cyclotomicLocalRing_iff.mpr ⟨⟨z, hz⟩, 1, by simp, by simp⟩

/-- The `cyclotomicSubring p`-algebra structure on `cyclotomicLocalRing p` given by inclusion. -/
noncomputable instance instAlgebraCyclotomicSubringLocal :
    Algebra (cyclotomicSubring p) (cyclotomicLocalRing p) :=
  (Subring.inclusion (cyclotomicSubring_le_cyclotomicLocalRing p)).toAlgebra

/-- Coercion of `algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) a` to `ℂ`. -/
@[simp] theorem coe_algebraMap_cyclotomicSubring (a : cyclotomicSubring p) :
    ((algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) a : cyclotomicLocalRing p) : ℂ) =
      (a : ℂ) := by unfold instAlgebraCyclotomicSubringLocal; rfl

private lemma subringMod_ne_zero_of_mem_primeCompl {b : cyclotomicSubring p}
    (hb : b ∈ (oneSubQIdeal p).primeCompl) : cyclotomicSubringToZMod p b ≠ 0 := fun h0 ↦
  hb (show b ∈ oneSubQIdeal p by rw [← ker_cyclotomicSubringToZMod p, RingHom.mem_ker]; exact h0)

private lemma coe_ne_zero_of_subringMod_ne_zero {b : cyclotomicSubring p}
    (hb : cyclotomicSubringToZMod p b ≠ 0) : (b : ℂ) ≠ 0 := fun h0 ↦
  hb (by rw [show b = 0 from Subtype.ext h0, map_zero])

/-- `cyclotomicLocalRing p` is the localization of `cyclotomicSubring p` at `oneSubQIdeal p`. -/
instance isLocalization_cyclotomicLocalRing :
    IsLocalization.AtPrime (cyclotomicLocalRing p) (oneSubQIdeal p) where
  map_units := fun ⟨b, hb⟩ ↦ by
    have hb_ne := subringMod_ne_zero_of_mem_primeCompl p hb
    have hbC := coe_ne_zero_of_subringMod_ne_zero p hb_ne
    have hinv : (b : ℂ)⁻¹ ∈ cyclotomicLocalRing p :=
      mem_cyclotomicLocalRing_iff.mpr ⟨1, b, hb_ne, by simp [mul_inv_cancel₀ hbC]⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(b : ℂ)⁻¹, hinv⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, coe_algebraMap_cyclotomicSubring, Subring.coe_one]
    exact mul_inv_cancel₀ hbC
  surj := fun ⟨z, hz⟩ ↦ by
    rcases mem_cyclotomicLocalRing_iff.mp hz with ⟨a, b, hb, hbz⟩
    have hb' : b ∈ (oneSubQIdeal p).primeCompl := fun hmem ↦
      hb (by rw [← RingHom.mem_ker, ker_cyclotomicSubringToZMod p]; exact hmem)
    refine ⟨(a, ⟨b, hb'⟩), Subtype.ext ?_⟩
    rw [Subring.coe_mul, coe_algebraMap_cyclotomicSubring, coe_algebraMap_cyclotomicSubring,
      mul_comm]; exact hbz
  exists_of_eq := fun {x y} hxy ↦ by
    have hxy' : x = y := Subtype.ext (by
      simpa using congrArg (fun u : cyclotomicLocalRing p ↦ (u : ℂ)) hxy)
    exact ⟨1, by rw [hxy']⟩

/-- `1 - qRoot p` belongs to `cyclotomicLocalRing p`. -/
theorem one_sub_qRoot_mem_cyclotomicLocalRing : 1 - qRoot p ∈ cyclotomicLocalRing p :=
  cyclotomicSubring_le_cyclotomicLocalRing p (one_sub_qRoot_mem_cyclotomicSubring p)

/-- The generator $1 - q_p$ viewed as an element of `cyclotomicLocalRing p`. -/
noncomputable def oneSubQLocalGen : cyclotomicLocalRing p :=
  ⟨1 - qRoot p, one_sub_qRoot_mem_cyclotomicLocalRing p⟩

/-- Definitional equation for `oneSubQLocalGen`. -/
theorem oneSubQLocalGen_def :
    oneSubQLocalGen p = ⟨1 - qRoot p, one_sub_qRoot_mem_cyclotomicLocalRing p⟩ := by
  unfold oneSubQLocalGen; rfl

/-- Coercion of `oneSubQLocalGen p` to `ℂ`. -/
@[simp] theorem coe_oneSubQLocalGen : (oneSubQLocalGen p : ℂ) = 1 - qRoot p := by
  unfold oneSubQLocalGen; rfl

/-- The canonical residue homomorphism $\mathcal{O}_p \to \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def cyclotomicLocalToZMod : cyclotomicLocalRing p →+* ZMod p :=
  IsLocalization.lift (M := (oneSubQIdeal p).primeCompl) (g := cyclotomicSubringToZMod p)
    (fun y ↦ isUnit_iff_ne_zero.mpr (subringMod_ne_zero_of_mem_primeCompl p y.2))

/-- `cyclotomicLocalToZMod p` extends `cyclotomicSubringToZMod p` along the inclusion. -/
@[simp] theorem cyclotomicLocalToZMod_algebraMap (a : cyclotomicSubring p) :
    cyclotomicLocalToZMod p (algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) a) =
      cyclotomicSubringToZMod p a := IsLocalization.lift_eq _ a

/-- `cyclotomicLocalToZMod p` is surjective onto `ZMod p`. -/
theorem cyclotomicLocalToZMod_surjective : Function.Surjective (cyclotomicLocalToZMod p) :=
  fun y ↦ by
    rcases cyclotomicSubringToZMod_surjective p y with ⟨a, rfl⟩
    exact ⟨algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) a,
      cyclotomicLocalToZMod_algebraMap p a⟩

/-- The kernel of `cyclotomicLocalToZMod p` is the principal ideal `(1 - q_p)` in
$\mathcal{O}_p$. -/
theorem ker_cyclotomicLocalToZMod :
    RingHom.ker (cyclotomicLocalToZMod p) = Ideal.span {oneSubQLocalGen p} := by
  have hgen : oneSubQLocalGen p =
      algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) (oneSubQGen p) :=
    Subtype.ext (by simp)
  apply le_antisymm
  · intro z hz
    rcases mem_cyclotomicLocalRing_iff.mp z.2 with ⟨a, b, hb, hbz⟩
    have hmul : algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) b * z =
        algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) a :=
      Subtype.ext (by rw [Subring.coe_mul, coe_algebraMap_cyclotomicSubring,
        coe_algebraMap_cyclotomicSubring]; exact hbz)
    have ha0 : cyclotomicSubringToZMod p a = 0 := by
      have hmap := congrArg (cyclotomicLocalToZMod p) hmul
      rw [map_mul, cyclotomicLocalToZMod_algebraMap, cyclotomicLocalToZMod_algebraMap,
        RingHom.mem_ker.mp hz, mul_zero] at hmap; exact hmap.symm
    have ha_mem : a ∈ oneSubQIdeal p := by
      rw [← ker_cyclotomicSubringToZMod p, RingHom.mem_ker]; exact ha0
    rw [oneSubQIdeal_def, Ideal.mem_span_singleton] at ha_mem
    rcases ha_mem with ⟨r, rfl⟩
    have hb_mem : b ∈ (oneSubQIdeal p).primeCompl := fun hmem ↦
      hb (by rw [← RingHom.mem_ker, ker_cyclotomicSubringToZMod p]; exact hmem)
    rcases IsLocalization.map_units (cyclotomicLocalRing p) ⟨b, hb_mem⟩ with ⟨u, hu⟩
    have hz_eq : z = oneSubQLocalGen p *
        (↑u⁻¹ * algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) r) := by
      calc z = ↑u⁻¹ * ((u : cyclotomicLocalRing p) * z) := by simp
        _ = oneSubQLocalGen p *
              (↑u⁻¹ * algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) r) := by
          rw [hu, hmul, map_mul, hgen]; ring
    rw [Ideal.mem_span_singleton, hz_eq]; exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hgen,
      cyclotomicLocalToZMod_algebraMap, cyclotomicSubringToZMod_oneSubQGen]

/-- The residue field isomorphism $\mathcal{O}_p / (1 - q_p) \simeq \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def cyclotomicResidueEquiv :
    (cyclotomicLocalRing p ⧸ Ideal.span {oneSubQLocalGen p}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_cyclotomicLocalToZMod p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (cyclotomicLocalToZMod_surjective p))

/-- Action of `cyclotomicResidueEquiv p` on cosets. -/
@[simp] theorem cyclotomicResidueEquiv_mk (z : cyclotomicLocalRing p) :
    cyclotomicResidueEquiv p (Ideal.Quotient.mk _ z) = cyclotomicLocalToZMod p z := by
  unfold cyclotomicResidueEquiv; simp

/-! ### Totalized reduction `cyclotomicMod` and arithmetic API -/

/-- Totalized reduction $\mathbb{C} \to \mathbb{Z}/p\mathbb{Z}$ returning the residue modulo
$(1 - q_p)$ on $\mathcal{O}_p$ and `0` outside $\mathcal{O}_p$. -/
noncomputable def cyclotomicMod (z : ℂ) : ZMod p :=
  @dite _ (z ∈ cyclotomicLocalRing p) (Classical.propDecidable _)
    (fun hz ↦ cyclotomicLocalToZMod p ⟨z, hz⟩) (fun _ ↦ 0)

/-- `qRoot p` belongs to `cyclotomicLocalRing p`. -/
theorem qRoot_mem_cyclotomicLocalRing : qRoot p ∈ cyclotomicLocalRing p :=
  cyclotomicSubring_le_cyclotomicLocalRing p (qRoot_mem_cyclotomicSubring p)

/-- Every integer belongs to `cyclotomicLocalRing p`. -/
theorem intCast_mem_cyclotomicLocalRing (n : ℤ) : (n : ℂ) ∈ cyclotomicLocalRing p :=
  intCast_mem (cyclotomicLocalRing p) n

/-- Every natural number belongs to `cyclotomicLocalRing p`. -/
theorem natCast_mem_cyclotomicLocalRing (n : ℕ) : (n : ℂ) ∈ cyclotomicLocalRing p :=
  natCast_mem (cyclotomicLocalRing p) n

end CyclotomicLocalExplicit

section CyclotomicModAPI

variable {p : ℕ} [Fact p.Prime]

/-- On elements of `cyclotomicLocalRing p`, `cyclotomicMod p` equals `cyclotomicLocalToZMod p`. -/
theorem cyclotomicMod_of_mem {z : ℂ} (hz : z ∈ cyclotomicLocalRing p) :
    cyclotomicMod p z = cyclotomicLocalToZMod p ⟨z, hz⟩ := by
  unfold cyclotomicMod; simp [hz]

/-- Outside `cyclotomicLocalRing p`, `cyclotomicMod p` vanishes. -/
theorem cyclotomicMod_of_not_mem {z : ℂ} (hz : z ∉ cyclotomicLocalRing p) :
    cyclotomicMod p z = 0 := by
  unfold cyclotomicMod; simp [hz]

private lemma cyclotomicMod_eq_of_coe {z : ℂ} (hz : z ∈ cyclotomicLocalRing p)
    (w : cyclotomicLocalRing p) (hw : (w : ℂ) = z) :
    cyclotomicMod p z = cyclotomicLocalToZMod p w := by
  rw [cyclotomicMod_of_mem hz, show (⟨z, hz⟩ : cyclotomicLocalRing p) = w from Subtype.ext hw.symm]

/-- Two elements of `cyclotomicLocalRing p` have equal residues iff their difference lies in
`(1 - q_p)`. -/
theorem cyclotomicMod_eq_iff_sub_mem_span {x y : ℂ} (hx : x ∈ cyclotomicLocalRing p)
    (hy : y ∈ cyclotomicLocalRing p) :
    cyclotomicMod p x = cyclotomicMod p y ↔
      (⟨x, hx⟩ : cyclotomicLocalRing p) - ⟨y, hy⟩ ∈ Ideal.span {oneSubQLocalGen p} := by
  rw [cyclotomicMod_of_mem hx, cyclotomicMod_of_mem hy, ← ker_cyclotomicLocalToZMod p,
    RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Elements of `cyclotomicSubring p` belong to `cyclotomicLocalRing p`. -/
theorem mem_cyclotomicLocalRing_of_mem_subring {z : ℂ} (hz : z ∈ cyclotomicSubring p) :
    z ∈ cyclotomicLocalRing p := cyclotomicSubring_le_cyclotomicLocalRing p hz

/-- Any rational with denominator coprime to `p` lies in `cyclotomicLocalRing p`. -/
theorem ratCast_mem_cyclotomicLocalRing {q : ℚ} (hq : ¬ p ∣ q.den) :
    (q : ℂ) ∈ cyclotomicLocalRing p := by
  refine mem_cyclotomicLocalRing_iff.mpr ⟨(q.num : cyclotomicSubring p),
    (q.den : cyclotomicSubring p), ?_, ?_⟩
  · rw [map_natCast]; exact mt (ZMod.natCast_eq_zero_iff q.den p).mp hq
  · rw [Subring.coe_natCast, Subring.coe_intCast, Rat.cast_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]

/-- An element of `cyclotomicLocalRing p` with nonzero residue is nonzero in `ℂ`. -/
theorem ne_zero_of_cyclotomicMod_ne_zero {z : ℂ}
    (hz : z ∈ cyclotomicLocalRing p) (h : cyclotomicMod p z ≠ 0) : z ≠ 0 := fun h0 ↦
  h (by rw [cyclotomicMod_eq_of_coe hz 0 (by simp [h0]), map_zero])

/-- If `z ∈ cyclotomicLocalRing p` has nonzero residue, then `z⁻¹ ∈ cyclotomicLocalRing p`. -/
theorem inv_mem_cyclotomicLocalRing {z : ℂ} (hz : z ∈ cyclotomicLocalRing p)
    (hz0 : cyclotomicMod p z ≠ 0) : z⁻¹ ∈ cyclotomicLocalRing p := by
  rcases mem_cyclotomicLocalRing_iff.mp hz with ⟨a, b, hb, hbz⟩
  have hmul : algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) b * ⟨z, hz⟩ =
      algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p) a :=
    Subtype.ext (by rw [Subring.coe_mul, coe_algebraMap_cyclotomicSubring,
      coe_algebraMap_cyclotomicSubring]; exact hbz)
  have hmap := congrArg (cyclotomicLocalToZMod p) hmul
  rw [map_mul, cyclotomicLocalToZMod_algebraMap, cyclotomicLocalToZMod_algebraMap,
    ← cyclotomicMod_of_mem hz] at hmap
  refine mem_cyclotomicLocalRing_iff.mpr ⟨b, a, by rw [← hmap]; exact mul_ne_zero hb hz0, ?_⟩
  rw [← hbz, mul_assoc, mul_inv_cancel₀ (ne_zero_of_cyclotomicMod_ne_zero hz hz0), mul_one]

/-- Closure of `cyclotomicLocalRing p` under division by elements with nonzero residue. -/
theorem div_mem_cyclotomicLocalRing {a b : ℂ} (ha : a ∈ cyclotomicLocalRing p)
    (hb : b ∈ cyclotomicLocalRing p) (hb0 : cyclotomicMod p b ≠ 0) :
    a / b ∈ cyclotomicLocalRing p := by
  rw [div_eq_mul_inv]; exact (cyclotomicLocalRing p).mul_mem ha (inv_mem_cyclotomicLocalRing hb hb0)

/-- Closure of `cyclotomicLocalRing p` under finite sums. -/
theorem sum_mem_cyclotomicLocalRing {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, f i ∈ cyclotomicLocalRing p) : (∑ i ∈ s, f i) ∈ cyclotomicLocalRing p :=
  (cyclotomicLocalRing p).sum_mem hf

/-- Closure of `cyclotomicLocalRing p` under finite products. -/
theorem prod_mem_cyclotomicLocalRing {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, f i ∈ cyclotomicLocalRing p) : (∏ i ∈ s, f i) ∈ cyclotomicLocalRing p :=
  (cyclotomicLocalRing p).prod_mem hf

/-- `cyclotomicMod p` preserves addition on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_add {x y : ℂ} (hx : x ∈ cyclotomicLocalRing p)
    (hy : y ∈ cyclotomicLocalRing p) :
    cyclotomicMod p (x + y) = cyclotomicMod p x + cyclotomicMod p y := by
  rw [cyclotomicMod_eq_of_coe ((cyclotomicLocalRing p).add_mem hx hy) (⟨x, hx⟩ + ⟨y, hy⟩) (by simp),
    map_add, ← cyclotomicMod_of_mem hx, ← cyclotomicMod_of_mem hy]

/-- `cyclotomicMod p` preserves subtraction on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_sub {x y : ℂ} (hx : x ∈ cyclotomicLocalRing p)
    (hy : y ∈ cyclotomicLocalRing p) :
    cyclotomicMod p (x - y) = cyclotomicMod p x - cyclotomicMod p y := by
  rw [cyclotomicMod_eq_of_coe ((cyclotomicLocalRing p).sub_mem hx hy) (⟨x, hx⟩ - ⟨y, hy⟩) (by simp),
    map_sub, ← cyclotomicMod_of_mem hx, ← cyclotomicMod_of_mem hy]

/-- `cyclotomicMod p` preserves negation on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_neg {x : ℂ} (hx : x ∈ cyclotomicLocalRing p) :
    cyclotomicMod p (-x) = -cyclotomicMod p x := by
  rw [cyclotomicMod_eq_of_coe ((cyclotomicLocalRing p).neg_mem hx) (-⟨x, hx⟩) (by simp), map_neg,
    ← cyclotomicMod_of_mem hx]

/-- `cyclotomicMod p` preserves multiplication on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_mul {x y : ℂ} (hx : x ∈ cyclotomicLocalRing p)
    (hy : y ∈ cyclotomicLocalRing p) :
    cyclotomicMod p (x * y) = cyclotomicMod p x * cyclotomicMod p y := by
  rw [cyclotomicMod_eq_of_coe ((cyclotomicLocalRing p).mul_mem hx hy) (⟨x, hx⟩ * ⟨y, hy⟩) (by simp),
    map_mul, ← cyclotomicMod_of_mem hx, ← cyclotomicMod_of_mem hy]

/-- `cyclotomicMod p` preserves natural-number powers on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_pow {x : ℂ} (hx : x ∈ cyclotomicLocalRing p) (n : ℕ) :
    cyclotomicMod p (x ^ n) = cyclotomicMod p x ^ n := by
  rw [cyclotomicMod_eq_of_coe ((cyclotomicLocalRing p).pow_mem hx n) (⟨x, hx⟩ ^ n) (by simp),
    map_pow, ← cyclotomicMod_of_mem hx]

/-- `cyclotomicMod p` preserves inverses of units of `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_inv {x : ℂ} (hx : x ∈ cyclotomicLocalRing p) (hx0 : cyclotomicMod p x ≠ 0) :
    cyclotomicMod p x⁻¹ = (cyclotomicMod p x)⁻¹ := eq_inv_of_mul_eq_one_right <| by
  rw [← cyclotomicMod_mul hx (inv_mem_cyclotomicLocalRing hx hx0),
    mul_inv_cancel₀ (ne_zero_of_cyclotomicMod_ne_zero hx hx0),
    cyclotomicMod_eq_of_coe (cyclotomicLocalRing p).one_mem 1 (by simp), map_one]

/-- `cyclotomicMod p` preserves quotients when the denominator has nonzero residue. -/
theorem cyclotomicMod_div {x y : ℂ} (hx : x ∈ cyclotomicLocalRing p)
    (hy : y ∈ cyclotomicLocalRing p) (hy0 : cyclotomicMod p y ≠ 0) :
    cyclotomicMod p (x / y) = cyclotomicMod p x / cyclotomicMod p y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, cyclotomicMod_mul hx (inv_mem_cyclotomicLocalRing hy hy0),
    cyclotomicMod_inv hy hy0]

/-- `cyclotomicMod p` preserves finite sums on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, f i ∈ cyclotomicLocalRing p) :
    cyclotomicMod p (∑ i ∈ s, f i) = ∑ i ∈ s, cyclotomicMod p (f i) := by
  rw [cyclotomicMod_eq_of_coe (sum_mem_cyclotomicLocalRing s hf)
    (∑ i ∈ s.attach, (⟨f i.1, hf i.1 i.2⟩ : cyclotomicLocalRing p))
    (by simp [Finset.sum_attach]), map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ (cyclotomicMod_of_mem (hf i.1 i.2)).symm).trans
    (Finset.sum_attach s fun i ↦ cyclotomicMod p (f i))

/-- `cyclotomicMod p` preserves finite products on `cyclotomicLocalRing p`. -/
theorem cyclotomicMod_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, f i ∈ cyclotomicLocalRing p) :
    cyclotomicMod p (∏ i ∈ s, f i) = ∏ i ∈ s, cyclotomicMod p (f i) := by
  rw [cyclotomicMod_eq_of_coe (prod_mem_cyclotomicLocalRing s hf)
    (∏ i ∈ s.attach, (⟨f i.1, hf i.1 i.2⟩ : cyclotomicLocalRing p))
    (by simp [Finset.prod_attach]), map_prod]
  exact (Finset.prod_congr rfl fun i _ ↦ (cyclotomicMod_of_mem (hf i.1 i.2)).symm).trans
    (Finset.prod_attach s fun i ↦ cyclotomicMod p (f i))

end CyclotomicModAPI

section CyclotomicModSpecialValues

variable (p : ℕ) [Fact p.Prime]

/-- `cyclotomicMod p 0 = 0`. -/
@[simp] theorem cyclotomicMod_zero : cyclotomicMod p 0 = 0 := by
  rw [cyclotomicMod_eq_of_coe (cyclotomicLocalRing p).zero_mem 0 (by simp), map_zero]

/-- `cyclotomicMod p 1 = 1`. -/
@[simp] theorem cyclotomicMod_one : cyclotomicMod p 1 = 1 := by
  rw [cyclotomicMod_eq_of_coe (cyclotomicLocalRing p).one_mem 1 (by simp), map_one]

/-- `cyclotomicMod p (n : ℂ) = (n : ZMod p)`. -/
@[simp] theorem cyclotomicMod_natCast (n : ℕ) : cyclotomicMod p (n : ℂ) = (n : ZMod p) := by
  rw [cyclotomicMod_eq_of_coe (natCast_mem_cyclotomicLocalRing p n) n (by simp), map_natCast]

/-- `cyclotomicMod p (n : ℂ) = (n : ZMod p)` for integers `n`. -/
@[simp] theorem cyclotomicMod_intCast (n : ℤ) : cyclotomicMod p (n : ℂ) = (n : ZMod p) := by
  rw [cyclotomicMod_eq_of_coe (intCast_mem_cyclotomicLocalRing p n) n (by simp), map_intCast]

/-- `qRoot p` reduces to `1` modulo `(1 - q_p)`. -/
@[simp] theorem cyclotomicMod_qRoot : cyclotomicMod p (qRoot p) = 1 := by
  rw [cyclotomicMod_eq_of_coe (qRoot_mem_cyclotomicLocalRing p)
    (algebraMap (cyclotomicSubring p) (cyclotomicLocalRing p)
      ⟨qRoot p, qRoot_mem_cyclotomicSubring p⟩) (by simp),
    cyclotomicLocalToZMod_algebraMap, cyclotomicSubringToZMod_qRoot]

/-- For every `n : ℕ`, $[n]_{q_p} \in \mathcal{O}_p$. -/
theorem qInt_qRoot_mem_cyclotomicLocalRing (n : ℕ) :
    QAnalogue.qInt (qRoot p) n ∈ cyclotomicLocalRing p :=
  mem_cyclotomicLocalRing_of_mem_subring (qInt_qRoot_mem_cyclotomicSubring p n)

/-- $[n]_{q_p} \equiv n \pmod{1 - q_p}$. -/
@[simp] theorem cyclotomicMod_qInt_qRoot (n : ℕ) :
    cyclotomicMod p (QAnalogue.qInt (qRoot p) n) = (n : ZMod p) := by
  rw [QAnalogue.qInt_def, cyclotomicMod_sum]
  · simp [cyclotomicMod_pow (qRoot_mem_cyclotomicLocalRing p)]
  · exact fun i _ ↦ (cyclotomicLocalRing p).pow_mem (qRoot_mem_cyclotomicLocalRing p) i

/-- For every `n : ℕ`, $[n]_{q_p}! \in \mathcal{O}_p$. -/
theorem qFactorial_qRoot_mem_cyclotomicLocalRing (n : ℕ) :
    QAnalogue.qFactorial (qRoot p) n ∈ cyclotomicLocalRing p := by
  rw [QAnalogue.qFactorial_def]
  exact prod_mem_cyclotomicLocalRing _ fun i _ ↦ qInt_qRoot_mem_cyclotomicLocalRing p (i + 1)

/-- $[n]_{q_p}! \equiv n! \pmod{1 - q_p}$. -/
@[simp] theorem cyclotomicMod_qFactorial_qRoot (n : ℕ) :
    cyclotomicMod p (QAnalogue.qFactorial (qRoot p) n) = (n.factorial : ZMod p) := by
  induction n with
  | zero => simp [QAnalogue.qFactorial_zero]
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ,
      cyclotomicMod_mul (qFactorial_qRoot_mem_cyclotomicLocalRing p n)
        (qInt_qRoot_mem_cyclotomicLocalRing p (n + 1)),
      ih, cyclotomicMod_qInt_qRoot, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- For every integer `a`, $\langle a \rangle_{q_p} \in \mathcal{O}_p$. -/
theorem qBracket_qRoot_mem_cyclotomicLocalRing (a : ℤ) :
    qBracket (qRoot p) a ∈ cyclotomicLocalRing p := by
  rw [qBracket_def]; split_ifs
  · exact qInt_qRoot_mem_cyclotomicLocalRing p a.toNat
  · exact (cyclotomicLocalRing p).neg_mem (qInt_qRoot_mem_cyclotomicLocalRing p (-a).toNat)

/-- $\langle a \rangle_{q_p} \equiv a \pmod{1 - q_p}$ for every integer `a`. -/
@[simp] theorem cyclotomicMod_qBracket_qRoot (a : ℤ) :
    cyclotomicMod p (qBracket (qRoot p) a) = (a : ZMod p) := by
  rw [qBracket_def]; split_ifs with h
  · rw [cyclotomicMod_qInt_qRoot, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [cyclotomicMod_neg (qInt_qRoot_mem_cyclotomicLocalRing p (-a).toNat),
      cyclotomicMod_qInt_qRoot, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      Int.cast_neg, neg_neg]

end CyclotomicModSpecialValues

/-- `cyclotomicMod p` agrees with the cast `ℚ → ZMod p` on rationals with denominator
coprime to `p`. -/
theorem cyclotomicMod_ratCast {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    cyclotomicMod p (q : ℂ) = (q : ZMod p) := by
  have hden0 : cyclotomicMod p (q.den : ℂ) ≠ 0 := by
    rw [cyclotomicMod_natCast]; exact mt (ZMod.natCast_eq_zero_iff q.den p).mp hq
  rw [Rat.cast_def, Rat.cast_def, cyclotomicMod_div (intCast_mem_cyclotomicLocalRing p q.num)
    (natCast_mem_cyclotomicLocalRing p q.den) hden0, cyclotomicMod_intCast, cyclotomicMod_natCast]

end Papers.arxiv_2609_18271
