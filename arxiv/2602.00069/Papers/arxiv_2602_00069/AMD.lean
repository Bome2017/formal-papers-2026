module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailsa Robertson, Christian Schaffner,
   Sebastian R. Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater
   QKD Networks", arXiv:2602.00069, https://arxiv.org/abs/2602.00069. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Algebraic Manipulation Detection (AMD) Codes

Formalization of Section 2.2 (`defn:amd-code` and `const:encode`) of Robertson, Schaffner, and
Verschoor, *Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks*
(`arXiv:2602.00069`), following Cramer–Dodis–Fehr–Padró–Wichs (2008).

## Main definitions

* `Papers.arxiv_2602_00069.AMDCode`: a probabilistic encoding and deterministic decoding pair
  with probability-1 correctness (`defn:amd-code`).
* `Papers.arxiv_2602_00069.AMDCode.IsDeltaAMD`: the `δ`-AMD security property against arbitrary
  additive group shifts (`defn:amd-code`).
* `Papers.arxiv_2602_00069.cdfpwTag`, `Papers.arxiv_2602_00069.cdfpwEncode`,
  `Papers.arxiv_2602_00069.cdfpwDecode`, `Papers.arxiv_2602_00069.cdfpwAMDCode`:
  the polynomial AMD code of `const:encode` over a finite field `F` of size `q` and characteristic
  `p` with `p ∤ (d + 2)`.

## Main results

* `Papers.arxiv_2602_00069.cdfpwAMDCode_isDeltaAMD`: Construction 1 (`const:encode`) is a
  `((d + 1) / |F|)`-AMD code whenever `((d + 2 : ℕ) : F) ≠ 0`.
* `Papers.arxiv_2602_00069.cdfpwAMDCode_isDeltaAMD_of_not_dvd`: equivalent statement in terms of
  `¬ ringChar F ∣ (d + 2)`.
-/

public section

namespace Papers.arxiv_2602_00069

open scoped ENNReal
open Polynomial

/-- An Algebraic Manipulation Detection (AMD) code (`defn:amd-code`, `main.tex:550-566`):
a probabilistic encoding map `encode : S → PMF G` into a target group `G` and a deterministic
decoding map `decode : G → Option S` (where `none` represents `⊥`) that decodes every supported
codeword back to `some s`. -/
@[ext]
structure AMDCode (S G : Type*) where
  /-- Probabilistic encoding algorithm `Encode : S → G`. -/
  encode : S → PMF G
  /-- Deterministic decoding algorithm `Decode : G → S ∪ {⊥}`. -/
  decode : G → Option S
  /-- Correctness: `Decode (Encode s) = s` with probability `1` for every `s : S`. -/
  correct : ∀ (s : S), ∀ c ∈ (encode s).support, decode c = some s

namespace AMDCode

variable {S G : Type*}

/-- Correctness expressed as probability `1` under `encode s`. -/
theorem decode_encode_prob_eq_one (code : AMDCode S G) (s : S) :
    (code.encode s).toOuterMeasure {c | code.decode c = some s} = 1 :=
  ((code.encode s).toOuterMeasure_apply_eq_one_iff _).2 fun c hc ↦ code.correct s c hc

/-- The forgery event for an AMD code under message `s` and shift `Δ`: the shifted codeword
decodes to a valid message different from `s` (`Decode (c + Δ) ∉ {s, ⊥}`). -/
@[expose] def forgeryEvent [Add G] (code : AMDCode S G) (s : S) (Δ : G) : Set G :=
  {c | code.decode (c + Δ) ≠ some s ∧ code.decode (c + Δ) ≠ none}

/-- Security property of a `δ`-AMD code (`defn:amd-code`, `main.tex:559-565`): for every message
`s : S` and shift `Δ : G`, `Pr[Decode (Encode s + Δ) ∉ {s, ⊥}] ≤ δ`. -/
@[expose] def IsDeltaAMD [Add G] (code : AMDCode S G) (δ : ℝ) : Prop :=
  ∀ (s : S) (Δ : G), ((code.encode s).toOuterMeasure (code.forgeryEvent s Δ)).toReal ≤ δ

/-- Monotonicity of `δ`-AMD security in `δ`. -/
theorem IsDeltaAMD.mono [Add G] {code : AMDCode S G} {δ δ' : ℝ}
    (h : code.IsDeltaAMD δ) (hle : δ ≤ δ') : code.IsDeltaAMD δ' :=
  fun s Δ ↦ (h s Δ).trans hle

/-- Zero shift never causes an AMD forgery when `G` is an `AddZeroClass`. -/
theorem forgeryEvent_zero [AddZeroClass G] (code : AMDCode S G) (s : S) :
    ((code.encode s).toOuterMeasure (code.forgeryEvent s 0)).toReal = 0 := by
  have hzero : (code.encode s).toOuterMeasure (code.forgeryEvent s 0) = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun c hc hforg ↦ ?_
    exact hforg.1 (by simpa only [add_zero] using code.correct s c hc)
  simp only [hzero, ENNReal.toReal_zero]

/-- Any `δ`-AMD code on a nonempty message space has `0 ≤ δ` when `G` has a zero. -/
theorem IsDeltaAMD.nonneg [Nonempty S] [AddZeroClass G] {code : AMDCode S G} {δ : ℝ}
    (h : code.IsDeltaAMD δ) : 0 ≤ δ := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have := h s 0
  rwa [forgeryEvent_zero] at this

end AMDCode

/-! ### Construction 1 (`const:encode`): Polynomial AMD code of Cramer et al. -/

section CDFPW

variable {F : Type*}

/-- The AMD authentication polynomial `f(x, s) = x^(d + 2) + ∑_{i = 1}^d s_i x^i`
(`const:encode`, `main.tex:575`), indexed with `Fin d`. -/
@[expose] def cdfpwTag [CommSemiring F] {d : ℕ} (x : F) (s : Fin d → F) : F :=
  x ^ (d + 2) + ∑ i : Fin d, s i * x ^ (i.val + 1)

/-- Probabilistic encoding `Encode(s) = (s, x, f(x, s))` for uniform `x ← F`
(`const:encode`, `main.tex:573-575`). -/
noncomputable def cdfpwEncode [CommSemiring F] [Fintype F] [Nonempty F] {d : ℕ}
    (s : Fin d → F) : PMF ((Fin d → F) × F × F) :=
  (Cslib.Probability.PMF.uniformOfFintype F).map fun x ↦ (s, x, cdfpwTag x s)

/-- Deterministic decoding of `(s', x', σ')` (`const:encode`, `main.tex:577-582`):
returns `some s'` iff `f(x', s') = σ'`, and `none` (`⊥`) otherwise. -/
@[expose] def cdfpwDecode [CommSemiring F] [DecidableEq F] {d : ℕ}
    (c : (Fin d → F) × F × F) : Option (Fin d → F) :=
  if cdfpwTag c.2.1 c.1 = c.2.2 then some c.1 else none

/-- Construction 1 (`const:encode`, `main.tex:569-583`) packaged as an `AMDCode`
from `Fin d → F` to `(Fin d → F) × F × F`. -/
noncomputable def cdfpwAMDCode [CommSemiring F] [Fintype F] [Nonempty F] [DecidableEq F] (d : ℕ) :
    AMDCode (Fin d → F) ((Fin d → F) × F × F) where
  encode := cdfpwEncode
  decode := cdfpwDecode
  correct s c hc := by
    simp only [cdfpwEncode, PMF.mem_support_map_iff] at hc
    obtain ⟨x, _, rfl⟩ := hc
    simp only [cdfpwDecode, ↓reduceIte]

/-- The difference polynomial whose roots characterize successful forgeries against `cdfpwAMDCode`
for message `s` and shift `(Δs, Δx, Δσ)`. -/
private noncomputable def cdfpwDiffPoly [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δσ : F) : F[X] :=
  ((X + C Δx) ^ (d + 2) - X ^ (d + 2)) +
    (∑ i : Fin d, (C (s i + Δs i) * (X + C Δx) ^ (i.val + 1) - C (s i) * X ^ (i.val + 1))) -
    C Δσ

private theorem eval_finset_sum_aux {ι : Type*} [CommRing F] (t : Finset ι) (f : ι → F[X])
    (x : F) : (∑ i ∈ t, f i).eval x = ∑ i ∈ t, (f i).eval x :=
  map_sum (evalRingHom x) f t

private theorem coeff_finset_sum_aux {ι : Type*} [CommRing F] (t : Finset ι) (f : ι → F[X])
    (k : ℕ) : (∑ i ∈ t, f i).coeff k = ∑ i ∈ t, (f i).coeff k :=
  map_sum (lcoeff F k) f t

private theorem eval_cdfpwDiffPoly [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δσ x : F) :
    (cdfpwDiffPoly s Δs Δx Δσ).eval x =
      cdfpwTag (x + Δx) (s + Δs) - cdfpwTag x s - Δσ := by
  simp only [cdfpwDiffPoly, cdfpwTag, eval_sub, eval_add, eval_pow, eval_X, eval_C,
    eval_finset_sum_aux, eval_mul, Pi.add_apply, Finset.sum_sub_distrib]
  abel

private theorem coeff_X_add_C_pow [CommRing F] (a : F) (m k : ℕ) :
    ((X + C a) ^ m).coeff k = if k ≤ m then (m.choose k : F) * a ^ (m - k) else 0 := by
  rw [add_pow, coeff_finset_sum_aux]
  have hterm (b : ℕ) :
      (X ^ b * C a ^ (m - b) * (m.choose b : F[X])).coeff k =
        if k = b then (m.choose b : F) * a ^ (m - b) else 0 := by
    have hrew : X ^ b * C a ^ (m - b) * (m.choose b : F[X]) =
        C ((m.choose b : F) * a ^ (m - b)) * X ^ b := by
      rw [← C_pow, ← C_eq_natCast, C_mul]
      ring
    rw [hrew, coeff_C_mul_X_pow]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  by_cases hkm : k ≤ m
  · have hk : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
    simp only [hkm, hk, ↓reduceIte]
  · have hk : k ∉ Finset.range (m + 1) := by
      simp only [Finset.mem_range, not_lt]
      omega
    simp only [hkm, hk, ↓reduceIte]

private theorem coeff_cdfpwDiffPoly_eq_zero_of_gt [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δσ : F) {k : ℕ} (hk : d + 1 < k) :
    (cdfpwDiffPoly s Δs Δx Δσ).coeff k = 0 := by
  have h1 : ((X + C Δx) ^ (d + 2) - X ^ (d + 2)).coeff k = 0 := by
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_pow]
    by_cases hkeq : k = d + 2
    · subst hkeq
      simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
        mul_one, sub_self]
    · have hgt : ¬ k ≤ d + 2 := by omega
      simp only [hgt, ↓reduceIte, hkeq, sub_self]
  have h2 : ∑ i : Fin d,
      ((C (s i + Δs i) * (X + C Δx) ^ (i.val + 1) - C (s i) * X ^ (i.val + 1)).coeff k) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ¬ k ≤ i.val + 1 := by omega
    have hne : k ≠ i.val + 1 := by omega
    rw [coeff_sub, coeff_C_mul, coeff_X_add_C_pow, coeff_C_mul, coeff_X_pow]
    simp only [hi, ↓reduceIte, hne, mul_zero, sub_self]
  rw [cdfpwDiffPoly, coeff_sub, coeff_add, coeff_finset_sum_aux, coeff_C]
  simp only [show k ≠ 0 by omega, ↓reduceIte, sub_zero, h1, h2, add_zero]

private theorem natDegree_cdfpwDiffPoly_le [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δσ : F) :
    (cdfpwDiffPoly s Δs Δx Δσ).natDegree ≤ d + 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_cdfpwDiffPoly_eq_zero_of_gt s Δs Δx Δσ hk

private theorem coeff_cdfpwDiffPoly_succ [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δσ : F) :
    (cdfpwDiffPoly s Δs Δx Δσ).coeff (d + 1) = ((d + 2 : ℕ) : F) * Δx := by
  have h1 : ((X + C Δx) ^ (d + 2) - X ^ (d + 2)).coeff (d + 1) = ((d + 2 : ℕ) : F) * Δx := by
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_pow]
    have hle : d + 1 ≤ d + 2 := by omega
    have hne : d + 1 ≠ d + 2 := by omega
    have hsub : d + 2 - (d + 1) = 1 := by omega
    have hch : (d + 2).choose (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
    simp only [hle, ↓reduceIte, hne, hsub, pow_one, hch, sub_zero]
  have h2 : ∑ i : Fin d,
      ((C (s i + Δs i) * (X + C Δx) ^ (i.val + 1) - C (s i) * X ^ (i.val + 1)).coeff (d + 1)) =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ¬ d + 1 ≤ i.val + 1 := by omega
    have hne : d + 1 ≠ i.val + 1 := by omega
    rw [coeff_sub, coeff_C_mul, coeff_X_add_C_pow, coeff_C_mul, coeff_X_pow]
    simp only [hi, ↓reduceIte, hne, mul_zero, sub_self]
  rw [cdfpwDiffPoly, coeff_sub, coeff_add, coeff_finset_sum_aux, coeff_C]
  simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, h1, h2, add_zero]

private theorem cdfpwDiffPoly_ne_zero [Field F] {d : ℕ}
    (hd : ((d + 2 : ℕ) : F) ≠ 0) (s : Fin d → F) {Δs : Fin d → F}
    (hΔs : Δs ≠ 0) (Δx Δσ : F) :
    cdfpwDiffPoly s Δs Δx Δσ ≠ 0 := by
  by_cases hΔx : Δx ≠ 0
  · intro hzero
    have hcoeff := congrArg (fun P : F[X] ↦ P.coeff (d + 1)) hzero
    rw [coeff_cdfpwDiffPoly_succ, coeff_zero] at hcoeff
    exact mul_ne_zero hd hΔx hcoeff
  · push Not at hΔx
    subst hΔx
    have hex : ∃ i : Fin d, Δs i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hΔs (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    intro hzero
    have hcoeff := congrArg (fun P : F[X] ↦ P.coeff (i₀.val + 1)) hzero
    rw [cdfpwDiffPoly, map_zero, add_zero, sub_self, zero_add, coeff_sub,
      coeff_finset_sum_aux, coeff_C, coeff_zero] at hcoeff
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero] at hcoeff
    have hterm : ∀ i : Fin d,
        (C (s i + Δs i) * X ^ (i.val + 1) - C (s i) * X ^ (i.val + 1)).coeff (i₀.val + 1) =
          if i = i₀ then Δs i₀ else 0 := by
      intro i
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow]
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one, add_sub_cancel_left]
      · have hne : i₀.val + 1 ≠ i.val + 1 := fun h ↦ hi (Fin.ext (Nat.succ.inj h).symm)
        simp only [hne, ↓reduceIte, mul_zero, sub_zero, hi]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hi₀ hcoeff

/-- **Security of Construction 1** (`const:encode`, `main.tex:568-583`, Cramer et al. [cdfpw08]):
over a finite field `F` with `((d + 2 : ℕ) : F) ≠ 0`, `cdfpwAMDCode d` is a
`((d + 1) / |F|)`-AMD code. -/
theorem cdfpwAMDCode_isDeltaAMD [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (hd : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwAMDCode (F := F) d).IsDeltaAMD ((d + 1 : ℝ) / Fintype.card F) := by
  intro s ⟨Δs, Δx, Δσ⟩
  rw [cdfpwAMDCode, AMDCode.forgeryEvent]
  dsimp only [cdfpwEncode, cdfpwDecode]
  rw [PMF.toOuterMeasure_map_apply]
  let E : Set F := {x | cdfpwTag (x + Δx) (s + Δs) = cdfpwTag x s + Δσ ∧ s + Δs ≠ s}
  have hpre : (fun x : F ↦ (s, x, cdfpwTag x s)) ⁻¹'
      {c | (if cdfpwTag (c + (Δs, Δx, Δσ)).2.1 (c + (Δs, Δx, Δσ)).1 = (c + (Δs, Δx, Δσ)).2.2
            then some (c + (Δs, Δx, Δσ)).1 else none) ≠ some s ∧
           (if cdfpwTag (c + (Δs, Δx, Δσ)).2.1 (c + (Δs, Δx, Δσ)).1 = (c + (Δs, Δx, Δσ)).2.2
            then some (c + (Δs, Δx, Δσ)).1 else none) ≠ none} = E := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, E]
    by_cases htag : cdfpwTag (x + Δx) (s + Δs) = cdfpwTag x s + Δσ
    · simp only [htag, ↓reduceIte, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true,
        and_true, true_and]
    · simp only [htag, ↓reduceIte, ne_eq, not_true_eq_false, and_false, false_and]
  rw [hpre]
  by_cases hΔs : Δs = 0
  · have hE : E = ∅ := by
      ext x
      simp only [E, hΔs, add_zero, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, and_false,
        Set.mem_empty_iff_false]
    rw [hE]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · classical
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard_le : (Finset.univ.filter (· ∈ E)).card ≤ d + 1 := by
      let P := cdfpwDiffPoly s Δs Δx Δσ
      have hPne : P ≠ 0 := cdfpwDiffPoly_ne_zero hd s hΔs Δx Δσ
      have hsub : Finset.univ.filter (· ∈ E) ⊆ P.roots.toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def, eval_cdfpwDiffPoly]
        rw [hx.2.1]
        ring
      calc
        (Finset.univ.filter (· ∈ E)).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ ≤ d + 1 := natDegree_cdfpwDiffPoly_le s Δs Δx Δσ
    have hcard_cast : ((Finset.univ.filter (· ∈ E)).card : ℝ) ≤ (d + 1 : ℝ) := by
      exact_mod_cast hcard_le
    exact div_le_div_of_nonneg_right hcard_cast (Nat.cast_nonneg _)

/-- Characteristic-divisibility phrasing of `cdfpwAMDCode_isDeltaAMD` (`const:encode`,
`main.tex:570-571`): if the field characteristic `ringChar F` does not divide `d + 2`, then
`cdfpwAMDCode d` is a `((d + 1) / |F|)`-AMD code. -/
theorem cdfpwAMDCode_isDeltaAMD_of_not_dvd [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (hp : ¬ ringChar F ∣ (d + 2)) :
    (cdfpwAMDCode (F := F) d).IsDeltaAMD ((d + 1 : ℝ) / Fintype.card F) :=
  cdfpwAMDCode_isDeltaAMD (mt (ringChar.spec F (d + 2)).mp hp)

/-- Non-degenerate intended-domain witness for Construction 1: over `F = ZMod 5` (`p = 5`) and
`d = 1` (`d + 2 = 3`, `5 ∤ 3`), `cdfpwAMDCode 1` is a `(2 / 5)`-AMD code. -/
theorem cdfpwAMDCode_zmod5_witness :
    (cdfpwAMDCode (F := ZMod 5) 1).IsDeltaAMD (2 / 5) := by
  have h3 : ((1 + 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := cdfpwAMDCode_isDeltaAMD (F := ZMod 5) (d := 1) h3
  rw [ZMod.card] at h
  simpa only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Nat.cast_ofNat] using h

end CDFPW

end Papers.arxiv_2602_00069
