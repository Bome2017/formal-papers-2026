module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.FunctionGrowth
public import Papers.arxiv_2602_19934.OraclePolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Student--Teacher Games: Core Definitions, Greedy Covering, and Chunk Schemes

This module defines the core Student--Teacher complexity classes and shared combinatorial and
polynomial-time encoding infrastructure used by both the adaptivity (`StudentTeacher`) and
parallelism (`StudentTeacherPar`) separations as well as the bounded-arithmetic separations
(`Separations`):

* `TFSigmaPProblem`, `TFSigmaPProblem.rel`: total search problems in `TFΣ^p_{i+2}`.
* `StudentTeacherClass`, `StudentTeacherClass.mono`: the classes `ST^{Σ^p_i}[r(m), q(m)]`.
* `exists_good_subset_card`, `two_mul_pred_pow_lt`, `exists_good_cover`: exact integer greedy
  covering lemma (`student-teacher.tex:39-50`).
* `finsetSortBits`, `insertPos`, `insertKey`, `lookupWitness`, `padBits`, `encodeIndexCE`,
  `chunkAt`, `ChunkScheme`, `flatChunkScheme`, `taggedChunkScheme`, `runHist`, and shared
  polynomial-size advice-encoding bounds.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial evaluation monotonicity and total search problems `TFΣ^p_{i+2}` -/

/-- Evaluation of a natural-number polynomial is monotone. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

/-- A total search problem in `TFΣ^p_{i+2}` (`introduction.tex:100-105`), specified by a
`Δ^p_{i+1}` verification predicate `φ(x, y, z)` and polynomial witness/counterexample length
bounds `pY`, `pZ`. -/
structure TFSigmaPProblem (i : ℕ) where
  /-- Polynomial upper bound on witness length `|y| ≤ pY(|x|)`. -/
  pY : Polynomial ℕ
  /-- Exact polynomial length `|z| = pZ(|x|)` of universal counterexamples. -/
  pZ : Polynomial ℕ
  /-- The `Δ^p_{i+1}` verification matrix `φ(x, y, z)`. -/
  φ : List Bool × List Bool × List Bool → Bool
  /-- `φ` is computable in polynomial time with oracle `canonicalSigmaPOracle i`. -/
  hφ : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) φ
    (encPair encBits (encPair encBits encBits)) encBool
  /-- Every valid witness is polynomially bounded by `pY(|x|)`. -/
  hbound : ∀ x y : List Bool,
    (∀ z : List Bool, z.length = pZ.eval x.length → φ (x, y, z) = true) →
    y.length ≤ pY.eval x.length
  /-- Totality: every input `x` admits a valid witness `y`. -/
  htotal : ∀ x : List Bool, ∃ y : List Bool,
    ∀ z : List Bool, z.length = pZ.eval x.length → φ (x, y, z) = true

/-- The underlying search relation `R(x, y) ↔ ∀ z ∈ {0,1}^{pZ(|x|)}, φ(x, y, z)` of a
`TFSigmaPProblem`. -/
def TFSigmaPProblem.rel {i : ℕ} (P : TFSigmaPProblem i) (x y : List Bool) : Prop :=
  ∀ z : List Bool, z.length = P.pZ.eval x.length → P.φ (x, y, z) = true

/-! ### Student--Teacher complexity classes `ST^{Σ^p_i}[r(m), q(m)]` -/

/-- Encoding for Student inputs `(x, round, history)`. -/
abbrev studentInputEnc :
    (List Bool × ℕ × List (List (List Bool))) ↪ List Bool :=
  encPair encBits (encPair encUnary (encList (encList encBits)))

theorem studentInputEnc_eq (x : List Bool) (t : ℕ) (h : List (List (List Bool))) :
    studentInputEnc (x, t, h) = frame x ++ (frame (encUnary t) ++ encList (encList encBits) h) := by
  simp only [studentInputEnc, encPair_apply, encBits_apply]

/-- The Student--Teacher complexity class `ST^{Σ^p_i}[r(m), q(m)]` (`introduction.tex:109-123`). -/
def StudentTeacherClass (i : ℕ) (r q : ℕ → ℕ) : Set (TFSigmaPProblem i) :=
  {P | ∃ f : List Bool × ℕ × List (List (List Bool)) → List (List Bool),
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) f studentInputEnc (encList encBits) ∧
    ∀ (x : List Bool) (zs : ℕ → List (List Bool)),
      (∀ t < r x.length, (zs t).length = q x.length ∧
        ∀ z ∈ zs t, z.length = P.pZ.eval x.length) →
      ∃ t < r x.length, ∃ j < q x.length,
        P.φ (x, (f (x, t, (List.range t).map zs)).getD j [], (zs t).getD j []) = true}

/-- Membership characterization for `StudentTeacherClass`. -/
theorem mem_StudentTeacherClass_iff {i : ℕ} {r q : ℕ → ℕ} {P : TFSigmaPProblem i} :
    P ∈ StudentTeacherClass i r q ↔
      ∃ f : List Bool × ℕ × List (List (List Bool)) → List (List Bool),
        ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) f
          studentInputEnc (encList encBits) ∧
        ∀ (x : List Bool) (zs : ℕ → List (List Bool)),
          (∀ t < r x.length, (zs t).length = q x.length ∧
            ∀ z ∈ zs t, z.length = P.pZ.eval x.length) →
          ∃ t < r x.length, ∃ j < q x.length,
            P.φ (x, (f (x, t, (List.range t).map zs)).getD j [], (zs t).getD j []) = true := by
  rfl

/-- Monotonicity of `StudentTeacherClass` in rounds `r` and queries `q` (when the smaller query
bound `q₁` is computable in polynomial time in unary so the Student can truncate wider histories).
-/
theorem StudentTeacherClass.mono {i : ℕ} {r₁ r₂ q₁ q₂ : ℕ → ℕ}
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hr : ∀ m, r₁ m ≤ r₂ m) (hq : ∀ m, q₁ m ≤ q₂ m) :
    StudentTeacherClass i r₁ q₁ ⊆ StudentTeacherClass i r₂ q₂ := by
  rintro P ⟨f, hf, hwin⟩
  let trimHist : List Bool × ℕ × List (List (List Bool)) →
      List Bool × ℕ × List (List (List Bool)) :=
    fun p => (p.1, p.2.1, p.2.2.map (fun row => row.take (q₁ p.1.length)))
  have htrim : ComputableInPolyTime trimHist studentInputEnc studentInputEnc := by
    have hx := ComputableInPolyTime.fst encBits (encPair encUnary (encList (encList encBits)))
    have hrnd := (ComputableInPolyTime.snd encBits
      (encPair encUnary (encList (encList encBits)))).fst'
    have hhist := (ComputableInPolyTime.snd encBits
      (encPair encUnary (encList (encList encBits)))).snd'
    have hqlen := hq₁.comp (ComputableInPolyTime.length_bits.comp hx)
    have hmap : ComputableInPolyTime
        (fun p : List Bool × ℕ × List (List (List Bool)) =>
          p.2.2.map (fun row => row.take (q₁ p.1.length)))
        studentInputEnc (encList (encList encBits)) := by
      refine ComputableInPolyTime.mapWithInput hhist ?_
      have harg1 := ComputableInPolyTime.fst studentInputEnc (encList encBits)
      have hrow := ComputableInPolyTime.snd studentInputEnc (encList encBits)
      exact ComputableInPolyTime.listTakeWithInput hrow (hqlen.comp harg1)
    exact hx.prod (hrnd.prod hmap)
  refine ⟨fun p => f (trimHist p), hf.preprocess htrim, fun x zs hzs => ?_⟩
  let zs' : ℕ → List (List Bool) := fun t => (zs t).take (q₁ x.length)
  have hzs' : ∀ t < r₁ x.length, (zs' t).length = q₁ x.length ∧
      ∀ z ∈ zs' t, z.length = P.pZ.eval x.length := by
    intro t ht
    have h2 := hzs t (lt_of_lt_of_le ht (hr x.length))
    refine ⟨?_, fun z hz => h2.2 z (List.mem_of_mem_take hz)⟩
    rw [List.length_take, h2.1]
    exact Nat.min_eq_left (hq x.length)
  obtain ⟨t, ht, j, hj, hφ⟩ := hwin x zs' hzs'
  refine ⟨t, lt_of_lt_of_le ht (hr x.length), j, lt_of_lt_of_le hj (hq x.length), ?_⟩
  have h2 := hzs t (lt_of_lt_of_le ht (hr x.length))
  have htake_getD : (zs' t).getD j [] = (zs t).getD j [] := by
    have hj1 : j < (zs' t).length := by rw [(hzs' t ht).1]; exact hj
    have hj2 : j < (zs t).length := lt_of_lt_of_le hj (by rw [h2.1]; exact hq x.length)
    rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2]
    simp [zs']
  have hmap_eq : ((List.range t).map zs).map (fun row => row.take (q₁ x.length)) =
      (List.range t).map zs' := by
    rw [List.map_map]; rfl
  simpa only [trimHist, hmap_eq, htake_getD] using hφ

/-- Deterministic round-by-round history generated by Student `f` against Teacher reply map `reply`.
-/
def runHist (f : List Bool × ℕ × List (List (List Bool)) → List (List Bool))
    (reply : List (List Bool) → List (List Bool)) (X : List Bool) :
    ℕ → List (List (List Bool))
  | 0 => []
  | t + 1 =>
    let prev := runHist f reply X t
    prev ++ [reply (f (X, t, prev))]

theorem runHist_zero (f : List Bool × ℕ × List (List (List Bool)) → List (List Bool))
    (reply : List (List Bool) → List (List Bool)) (X : List Bool) :
    runHist f reply X 0 = [] := by rfl

theorem runHist_succ (f : List Bool × ℕ × List (List (List Bool)) → List (List Bool))
    (reply : List (List Bool) → List (List Bool)) (X : List Bool) (t : ℕ) :
    runHist f reply X (t + 1) =
      runHist f reply X t ++ [reply (f (X, t, runHist f reply X t))] := by rfl

theorem runHist_length (f : List Bool × ℕ × List (List (List Bool)) → List (List Bool))
    (reply : List (List Bool) → List (List Bool)) (X : List Bool) (t : ℕ) :
    (runHist f reply X t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runHist, ih]

theorem runHist_eq_map (f : List Bool × ℕ × List (List (List Bool)) → List (List Bool))
    (reply : List (List Bool) → List (List Bool)) (X : List Bool) (t : ℕ) :
    runHist f reply X t =
      (List.range t).map (fun s => reply (f (X, s, runHist f reply X s))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runHist, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [ih]

/-! ### Exact integer greedy covering lemma (`student-teacher.tex:39-50`) -/

/-- Double-counting step: if every `p`-subset `A ⊆ U` contains an `x ∈ A` such that
`good (A.erase x) x`, and `p ≤ U.card` (`2 ≤ p`), then there is a `(p - 1)`-subset `S ⊆ U`
covered in at least `(U.card - (p - 1)) / p` good pairs (stated in exact integer form). -/
theorem exists_good_subset_card {α : Type*} [DecidableEq α] (U : Finset α)
    (good : Finset α → α → Prop) [∀ S x, Decidable (good S x)]
    {p : ℕ} (hp2 : 2 ≤ p) (hcard : p ≤ U.card)
    (hgood : ∀ A ⊆ U, A.card = p → ∃ x ∈ A, good (A.erase x) x) :
    ∃ S ⊆ U, S.card = p - 1 ∧
      U.card - (p - 1) ≤ p * (U.filter (fun x => x ∉ S ∧ good S x)).card := by
  classical
  let P_p := U.powersetCard p
  let P_pm1 := U.powersetCard (p - 1)
  let count (S : Finset α) : ℕ := (U.filter (fun x => x ∉ S ∧ good S x)).card
  let goodPairs : Finset (Finset α × α) :=
    P_pm1.sigma (fun S => U.filter (fun x => x ∉ S ∧ good S x))
      |>.image (fun q => (q.1, q.2))
  have hcard_gp : goodPairs.card = ∑ S ∈ P_pm1, count S := by
    have hinj : Set.InjOn (fun q : Σ _ : Finset α, α => (q.1, q.2))
        (P_pm1.sigma (fun S => U.filter (fun x => x ∉ S ∧ good S x)) : Set _) := by
      intro a _ b _ h
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
  have hchoose_le : U.card.choose p ≤ goodPairs.card := by
    have hP_p_card : P_p.card = U.card.choose p := Finset.card_powersetCard p U
    rw [← hP_p_card]
    let f : Finset α → Finset α × α := fun A =>
      if h : A ∈ P_p then
        let hA := Finset.mem_powersetCard.mp h
        let x := (hgood A hA.1 hA.2).choose
        (A.erase x, x)
      else (∅, Classical.choice ⟨(Finset.card_pos.mp (by omega : 0 < U.card)).choose⟩)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro A hA
      have hA0 : A ∈ P_p := hA
      have hfA : f A = (A.erase (hgood A (Finset.mem_powersetCard.mp hA0).1
          (Finset.mem_powersetCard.mp hA0).2).choose,
          (hgood A (Finset.mem_powersetCard.mp hA0).1
          (Finset.mem_powersetCard.mp hA0).2).choose) := by
        simp only [f, hA0, ↓reduceDIte]
      rw [hfA]
      have hA' := Finset.mem_powersetCard.mp hA0
      set x := (hgood A hA'.1 hA'.2).choose
      have hx : x ∈ A ∧ good (A.erase x) x := (hgood A hA'.1 hA'.2).choose_spec
      refine Finset.mem_image.mpr ⟨⟨A.erase x, x⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset x A).trans hA'.1, ?_⟩
        rw [Finset.card_erase_of_mem hx.1, hA'.2]
      · exact Finset.mem_filter.mpr ⟨hA'.1 hx.1, Finset.notMem_erase x A, hx.2⟩
    · intro A hA B hB hAB
      have hA0 : A ∈ P_p := hA
      have hB0 : B ∈ P_p := hB
      simp only [f, hA0, hB0, ↓reduceDIte, Prod.mk.injEq] at hAB
      have hA' := Finset.mem_powersetCard.mp hA0
      have hB' := Finset.mem_powersetCard.mp hB0
      have hxA := (hgood A hA'.1 hA'.2).choose_spec.1
      have hxB := (hgood B hB'.1 hB'.2).choose_spec.1
      rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hAB.1, hAB.2]
  have hsum_ge : (U.card - (p - 1)) * P_pm1.card ≤ p * ∑ S ∈ P_pm1, count S := by
    have hchoose_id : p * U.card.choose p = (U.card - (p - 1)) * U.card.choose (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      have h1 := Nat.choose_succ_right_eq U.card (p - 1)
      rw [← hp_eq] at h1
      calc p * U.card.choose p = U.card.choose p * p := Nat.mul_comm _ _
        _ = U.card.choose (p - 1) * (U.card - (p - 1)) := h1
        _ = (U.card - (p - 1)) * U.card.choose (p - 1) := Nat.mul_comm _ _
    rw [Finset.card_powersetCard, ← hchoose_id, ← hcard_gp]
    exact Nat.mul_le_mul_left p hchoose_le
  have hP_pm1_ne : P_pm1.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  have hsum_le' : ∑ _S ∈ P_pm1, (U.card - (p - 1)) ≤ ∑ S ∈ P_pm1, (p * count S) := by
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Finset.mul_sum]
    exact hsum_ge
  obtain ⟨S, hS_mem, hS_le⟩ := Finset.exists_le_of_sum_le hP_pm1_ne hsum_le'
  have hS' := Finset.mem_powersetCard.mp hS_mem
  exact ⟨S, hS'.1, hS'.2, hS_le⟩

/-- Elementary integer Bernoulli inequality: `2 * (p - 1) ^ p < p ^ p` for every `p ≥ 2`. -/
theorem two_mul_pred_pow_lt {p : ℕ} (hp : 2 ≤ p) : 2 * (p - 1) ^ p < p ^ p := by
  have hstep : ∀ (a k : ℕ), 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
    intro a k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have hprev : a ^ (k + 1) + (k + 1) * a ^ k ≤ (a + 1) ^ (k + 1) := by
          simpa only [Nat.add_sub_cancel] using ih (by omega)
        have h1 : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * a + (a + 1) ^ (k + 1) := by
          rw [pow_succ, mul_add, mul_one]
        have h2 : a ^ (k + 1) ≤ (a + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
        have h3 : (a ^ (k + 1) + (k + 1) * a ^ k) * a ≤ (a + 1) ^ (k + 1) * a :=
          Nat.mul_le_mul_right a hprev
        have h4 : (a ^ (k + 1) + (k + 1) * a ^ k) * a + a ^ (k + 1) =
            a ^ (k + 2) + (k + 2) * a ^ (k + 1) := by
          have : a ^ (k + 1) = a ^ k * a := pow_succ a k
          have : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
          nlinarith
        simpa only [Nat.add_sub_cancel] using (by omega :
          a ^ (k + 2) + (k + 2) * a ^ (k + 1) ≤ (a + 1) ^ (k + 2))
  have h1 := hstep (p - 1) p (by omega)
  have hp_eq : (p - 1) + 1 = p := by omega
  rw [hp_eq] at h1
  have hpos : 0 < (p - 1) ^ (p - 1) := Nat.pow_pos (by omega)
  have hmul : p * (p - 1) ^ (p - 1) = (p - 1) ^ p + (p - 1) ^ (p - 1) := by
    calc p * (p - 1) ^ (p - 1)
        = ((p - 1) + 1) * (p - 1) ^ (p - 1) := by rw [hp_eq]
      _ = (p - 1) * (p - 1) ^ (p - 1) + (p - 1) ^ (p - 1) := by rw [add_mul, one_mul]
      _ = (p - 1) ^ p + (p - 1) ^ (p - 1) := by rw [← pow_succ', hp_eq]
  omega

/-- **Exact integer greedy cover (`student-teacher.tex:39-50`)**: given `U` with `|U| ≤ 2^n` and
`2 ≤ p` such that every `p`-subset `A ⊆ U` has a good pair `(A.erase x, x)`, there exist at most
`n * p` subsets `S ∈ Ss` (`S ⊆ U`, `|S| = p - 1`) and a remainder `Qrem ⊆ U` (`|Qrem| < p`)
covering every element of `U`. -/
theorem exists_good_cover {α : Type*} [DecidableEq α] (U : Finset α)
    (good : Finset α → α → Prop)
    {n p : ℕ} (hp2 : 2 ≤ p) (hU : U.card ≤ 2 ^ n)
    (hgood : ∀ A ⊆ U, A.card = p → ∃ x ∈ A, good (A.erase x) x) :
    ∃ (Ss : List (Finset α)) (Qrem : Finset α),
      Ss.length ≤ n * p ∧
      (∀ S ∈ Ss, S ⊆ U ∧ S.card = p - 1) ∧
      Qrem ⊆ U ∧ Qrem.card < p ∧
      ∀ x ∈ U, x ∈ Qrem ∨ ∃ S ∈ Ss, x ∉ S ∧ good S x := by
  classical
  have hiter : ∀ k : ℕ, ∃ (Ss : List (Finset α)) (Uk : Finset α),
      Ss.length ≤ k ∧
      (∀ S ∈ Ss, S ⊆ U ∧ S.card = p - 1) ∧
      Uk ⊆ U ∧
      (∀ x ∈ U, x ∈ Uk ∨ ∃ S ∈ Ss, x ∉ S ∧ good S x) ∧
      p ^ k * (Uk.card - (p - 1)) ≤ (p - 1) ^ k * (U.card - (p - 1)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨[], U, le_rfl, (fun _ h => by cases h), Finset.Subset.rfl, (fun _ hx => Or.inl hx),
        by simp⟩
    | succ k ih =>
      obtain ⟨Ss, Uk, hlen, hSs, hUk_sub, hcov, hdecay⟩ := ih
      by_cases hlt : Uk.card < p
      · refine ⟨Ss, Uk, hlen.trans (Nat.le_succ k), hSs, hUk_sub, hcov, ?_⟩
        have hzero : Uk.card - (p - 1) = 0 := by omega
        rw [hzero, Nat.mul_zero]
        exact Nat.zero_le _
      · push Not at hlt
        have hgood_k : ∀ A ⊆ Uk, A.card = p → ∃ x ∈ A, good (A.erase x) x :=
          fun A hA hAc => hgood A (hA.trans hUk_sub) hAc
        obtain ⟨S, hS_sub, hS_card, hS_cnt⟩ := exists_good_subset_card Uk good hp2 hlt hgood_k
        let cov := Uk.filter (fun x => x ∉ S ∧ good S x)
        let Uk1 := Uk \ cov
        have hS_cnt' : Uk.card - (p - 1) ≤ p * cov.card := hS_cnt
        have hcov_sub : cov ⊆ Uk := Finset.filter_subset _ Uk
        have hcard_Uk1 : Uk1.card = Uk.card - cov.card := Finset.card_sdiff_of_subset hcov_sub
        have hstep_dec : p * (Uk1.card - (p - 1)) ≤ (p - 1) * (Uk.card - (p - 1)) := by
          have h2 : p * (Uk1.card - (p - 1)) + p * cov.card ≤ p * (Uk.card - (p - 1)) := by
            by_cases hbig : p - 1 ≤ Uk1.card
            · have : (Uk1.card - (p - 1)) + cov.card = Uk.card - (p - 1) := by omega
              rw [← mul_add, this]
            · have hzero : Uk1.card - (p - 1) = 0 := by omega
              rw [hzero, Nat.mul_zero, Nat.zero_add]
              have hle : cov.card ≤ Uk.card - (p - 1) := by
                have hdisj : S ⊆ Uk \ cov := by
                  intro y hy
                  exact Finset.mem_sdiff.mpr ⟨hS_sub hy, fun hc =>
                    (Finset.mem_filter.mp hc).2.1 hy⟩
                have := Finset.card_le_card hdisj
                rw [hS_card, hcard_Uk1] at this
                omega
              exact Nat.mul_le_mul_left p hle
          have h3 : (p - 1) * (Uk.card - (p - 1)) + (Uk.card - (p - 1)) =
              p * (Uk.card - (p - 1)) := by
            calc (p - 1) * (Uk.card - (p - 1)) + (Uk.card - (p - 1))
                = ((p - 1) + 1) * (Uk.card - (p - 1)) := by rw [add_mul, one_mul]
              _ = p * (Uk.card - (p - 1)) := by rw [show (p - 1) + 1 = p by omega]
          omega
        refine ⟨S :: Ss, Uk1, by simp [hlen], ?_, (Finset.sdiff_subset).trans hUk_sub, ?_, ?_⟩
        · intro S' hS'
          rcases List.mem_cons.mp hS' with rfl | hmem
          · exact ⟨hS_sub.trans hUk_sub, hS_card⟩
          · exact hSs S' hmem
        · intro x hx
          rcases hcov x hx with hxUk | ⟨S', hS', hnot, hg⟩
          · by_cases hxc : x ∈ cov
            · have hf := (Finset.mem_filter.mp hxc).2
              exact Or.inr ⟨S, List.mem_cons_self, hf.1, hf.2⟩
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxUk, hxc⟩)
          · exact Or.inr ⟨S', List.mem_cons_of_mem _ hS', hnot, hg⟩
        · calc p ^ (k + 1) * (Uk1.card - (p - 1))
              = p ^ k * (p * (Uk1.card - (p - 1))) := by rw [pow_succ, mul_assoc]
            _ ≤ p ^ k * ((p - 1) * (Uk.card - (p - 1))) := Nat.mul_le_mul_left _ hstep_dec
            _ = (p - 1) * (p ^ k * (Uk.card - (p - 1))) := by ring
            _ ≤ (p - 1) * ((p - 1) ^ k * (U.card - (p - 1))) := Nat.mul_le_mul_left _ hdecay
            _ = (p - 1) ^ (k + 1) * (U.card - (p - 1)) := by rw [pow_succ']; ring
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨[], U, Nat.zero_le _, (fun _ h => by cases h), Finset.Subset.rfl, by simp at hU; omega,
      fun _ hx => Or.inl hx⟩
  · obtain ⟨Ss, Qrem, hlen, hSs, hQsub, hcov, hdecay⟩ := hiter (n * p)
    have hlt_pow : (p - 1) ^ (n * p) * 2 ^ n < p ^ (n * p) := by
      have h1 : (p - 1) ^ (n * p) * 2 ^ n = (2 * (p - 1) ^ p) ^ n := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm p n, Nat.mul_comm]
      have h2 : (p ^ p) ^ n = p ^ (n * p) := by
        rw [← pow_mul, Nat.mul_comm]
      rw [h1, ← h2]
      exact Nat.pow_lt_pow_left (two_mul_pred_pow_lt hp2) hn0
    have hprod_lt : p ^ (n * p) * (Qrem.card - (p - 1)) < p ^ (n * p) := by
      calc p ^ (n * p) * (Qrem.card - (p - 1))
          ≤ (p - 1) ^ (n * p) * (U.card - (p - 1)) := hdecay
        _ ≤ (p - 1) ^ (n * p) * U.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ (p - 1) ^ (n * p) * 2 ^ n := Nat.mul_le_mul_left _ hU
        _ < p ^ (n * p) := hlt_pow
    have hQzero : Qrem.card - (p - 1) = 0 := by
      by_contra hne
      have hge1 : 1 ≤ Qrem.card - (p - 1) := Nat.pos_of_ne_zero hne
      have := Nat.mul_le_mul_left (p ^ (n * p)) hge1
      rw [Nat.mul_one] at this
      omega
    exact ⟨Ss, Qrem, hlen, hSs, hQsub, by omega, hcov⟩

/-! ### Sorted-list insertion, padding, and `ChunkScheme` -/

/-- Reflexive shortlex order on bit strings (`u ≤ v`). -/
def lexLe (u v : List Bool) : Prop := u = v ∨ lexLt u v = true

instance : DecidableRel lexLe := fun u v =>
  inferInstanceAs (Decidable (u = v ∨ lexLt u v = true))

instance : Std.Refl lexLe := ⟨fun _ => Or.inl rfl⟩

instance : Std.Total lexLe := ⟨fun u v => by
  by_cases h : u = v
  · exact Or.inl (Or.inl h)
  · rcases lexLt_total h with h1 | h2
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inr h2)⟩

instance : Std.Antisymm lexLe := ⟨fun u v huv hvu => by
  rcases huv with rfl | h1
  · rfl
  · rcases hvu with rfl | h2
    · rfl
    · have := lexLt_asym h1
      rw [h2] at this; cases this⟩

instance : IsTrans (List Bool) lexLe := ⟨fun u v w huv hvw => by
  rcases huv with rfl | h1
  · exact hvw
  · rcases hvw with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLt_trans h1 h2)⟩

/-- Two strictly `lexLt`-sorted lists that are permutations of each other are equal. -/
theorem eq_of_pairwise_lexLt_perm {l₁ l₂ : List (List Bool)}
    (h1 : l₁.Pairwise (fun u v => lexLt u v = true))
    (h2 : l₂.Pairwise (fun u v => lexLt u v = true))
    (hp : l₁.Perm l₂) : l₁ = l₂ := by
  have h1' : l₁.Pairwise lexLe := h1.imp (fun h => Or.inr h)
  have h2' : l₂.Pairwise lexLe := h2.imp (fun h => Or.inr h)
  exact hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => Std.Antisymm.antisymm _ _ h12 h21) h1' h2'

/-- Canonical `lexLt`-sorted list of elements of a finite set of bit strings. -/
def finsetSortBits (A : Finset (List Bool)) : List (List Bool) :=
  A.sort lexLe

theorem finsetSortBits_nodup (A : Finset (List Bool)) : (finsetSortBits A).Nodup :=
  Finset.sort_nodup A lexLe

theorem finsetSortBits_pairwise (A : Finset (List Bool)) :
    (finsetSortBits A).Pairwise (fun u v => lexLt u v = true) := by
  have hs : (finsetSortBits A).Pairwise lexLe := Finset.pairwise_sort A lexLe
  have hnd : (finsetSortBits A).Nodup := finsetSortBits_nodup A
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro i j hi hj hij
  have hle := hs i j hi hj hij
  have hne : (finsetSortBits A)[i] ≠ (finsetSortBits A)[j] := fun hEq =>
    Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  exact hle.resolve_left hne

theorem finsetSortBits_mem {A : Finset (List Bool)} {x : List Bool} :
    x ∈ finsetSortBits A ↔ x ∈ A := Finset.mem_sort lexLe

theorem finsetSortBits_length (A : Finset (List Bool)) :
    (finsetSortBits A).length = A.card := Finset.length_sort lexLe

/-- Insertion position of `x` into a pre-sorted list `S` of `(key, witness)` pairs. -/
def insertPos (S : List (List Bool × List Bool)) (x : List Bool) : ℕ :=
  S.countP (fun p => lexLt p.1 x)

theorem insertPos_eq (S : List (List Bool × List Bool)) (x : List Bool) :
    insertPos S x = S.countP (fun p => lexLt p.1 x) := by rfl

theorem insertPos_le_length (S : List (List Bool × List Bool)) (x : List Bool) :
    insertPos S x ≤ S.length := List.countP_le_length

/-- Inserting key `x` at its sorted position in `S.map Prod.fst`. -/
def insertKey (S : List (List Bool × List Bool)) (x : List Bool) : List (List Bool) :=
  let pos := insertPos S x
  (S.map Prod.fst).take pos ++ [x] ++ (S.map Prod.fst).drop pos

theorem insertKey_eq (S : List (List Bool × List Bool)) (x : List Bool) :
    insertKey S x =
      (S.map Prod.fst).take (insertPos S x) ++ [x] ++ (S.map Prod.fst).drop (insertPos S x) := by
  rfl

/-- Looking up the pre-stored witness of entry `l ≠ pos` in `S`. -/
def lookupWitness (S : List (List Bool × List Bool)) (pos l : ℕ) : List Bool :=
  if l < pos then (S.getD l ([], [])).2 else (S.getD (l - 1) ([], [])).2

theorem lookupWitness_eq (S : List (List Bool × List Bool)) (pos l : ℕ) :
    lookupWitness S pos l =
      if l < pos then (S.getD l ([], [])).2 else (S.getD (l - 1) ([], [])).2 := by
  rfl

theorem insertKey_eq_finsetSortBits {S : List (List Bool × List Bool)} {A : Finset (List Bool)}
    {x : List Bool}
    (hsorted : (S.map Prod.fst).Pairwise (fun u v => lexLt u v = true))
    (hkeys : ∀ u, u ∈ S.map Prod.fst ↔ u ∈ A)
    (hx : x ∉ A) :
    insertKey S x = finsetSortBits (insert x A) := by
  let ks := S.map Prod.fst
  let pos := insertPos S x
  have hpos_eq : pos = ks.countP (fun u => lexLt u x) := by
    simp only [pos, insertPos, ks, List.countP_map]
    rfl
  have hprefix : ∀ i (hi : i < ks.length),
      (lexLt ks[i] x = true ↔ i < pos) := by
    have hmono : ∀ i j (hi : i < ks.length) (hj : j < ks.length), i < j →
        lexLt ks[j] x = true → lexLt ks[i] x = true := by
      intro i j hi hj hij hlt
      exact lexLt_trans (List.pairwise_iff_getElem.mp hsorted i j hi hj hij) hlt
    have hsplit : ∃ m ≤ ks.length,
        (∀ i (hi : i < ks.length), i < m → lexLt ks[i] x = true) ∧
        (∀ i (hi : i < ks.length), m ≤ i → lexLt ks[i] x = false) := by
      let m := findFirstNat ks.length (fun i => !lexLt (ks.getD i []) x)
      refine ⟨m, findFirstNat_le _ _, fun i hi him => ?_, fun i hi hmi => ?_⟩
      · have hf := findFirstNat_min him
        rw [List.getD_eq_getElem _ _ hi] at hf
        cases h : lexLt ks[i] x <;> simp_all
      · by_contra htr
        have htr' : lexLt ks[i] x = true := by cases h : lexLt ks[i] x <;> simp_all
        have hm_lt : m < ks.length := lt_of_le_of_lt hmi hi
        have hspec := findFirstNat_spec hm_lt
        rw [List.getD_eq_getElem _ _ hm_lt] at hspec
        rcases lt_or_eq_of_le hmi with hlt | rfl
        · have := hmono m i hm_lt hi hlt htr'
          simp [this] at hspec
        · simp [htr'] at hspec
    obtain ⟨m, hm_le, hm_lt, hm_ge⟩ := hsplit
    have hm_count : ks.countP (fun u => lexLt u x) = m := by
      have hcnt : ∀ n ≤ ks.length,
          (ks.take n).countP (fun u => lexLt u x) = min n m := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          have hn' : n < ks.length := by omega
          rw [List.take_succ_eq_append_getElem hn', List.countP_append, ih (by omega),
            List.countP_cons, List.countP_nil]
          by_cases hnm : n < m
          · simp only [hm_lt n hn' hnm, ↓reduceIte, Nat.zero_add]; omega
          · simp only [hm_ge n hn' (by omega), Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
      have := hcnt ks.length le_rfl
      rw [List.take_length, Nat.min_eq_right hm_le] at this
      exact this
    rw [hpos_eq, hm_count]
    intro i hi
    constructor
    · intro h
      by_contra hge
      have := hm_ge i hi (by omega)
      rw [h] at this; cases this
    · exact hm_lt i hi
  have hpos_le : pos ≤ ks.length := by
    rw [hpos_eq]; exact List.countP_le_length
  have hpw : (insertKey S x).Pairwise (fun u v => lexLt u v = true) := by
    unfold insertKey
    change (ks.take pos ++ [x] ++ ks.drop pos).Pairwise (fun u v => lexLt u v = true)
    rw [List.append_assoc, List.singleton_append, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact hsorted.sublist (List.take_sublist pos ks)
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, hsorted.sublist (List.drop_sublist pos ks)⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_drop] at hj
      rw [List.getElem_drop]
      have hlt_len : pos + j < ks.length := by omega
      have hnotlt : lexLt ks[pos + j] x = false := by
        cases h : lexLt ks[pos + j] x
        · rfl
        · exfalso; have := (hprefix (pos + j) hlt_len).mp h; omega
      have hne : x ≠ ks[pos + j] := fun hEq => hx ((hkeys x).mp (hEq ▸ List.getElem_mem hlt_len))
      rcases lexLt_total hne with h1 | h2
      · exact h1
      · rw [hnotlt] at h2; cases h2
    · intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.length_take, Nat.min_eq_left hpos_le] at hi
      rw [List.getElem_take]
      have hi_len : i < ks.length := lt_of_lt_of_le hi hpos_le
      have hax : lexLt ks[i] x = true := (hprefix i hi_len).mpr hi
      rcases List.mem_cons.mp hb with rfl | hb_drop
      · exact hax
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb_drop
        rw [List.length_drop] at hj
        rw [List.getElem_drop]
        have hlt_ks : pos + j < ks.length := by omega
        exact List.pairwise_iff_getElem.mp hsorted i (pos + j) hi_len hlt_ks (by omega)
  have hperm : (insertKey S x).Perm (finsetSortBits (insert x A)) := by
    have hnd_ins : (insertKey S x).Nodup :=
      hpw.imp fun h hEq => by subst hEq; rw [lexLt_irrefl] at h; cases h
    refine (List.perm_ext_iff_of_nodup hnd_ins (finsetSortBits_nodup _)).mpr fun u => ?_
    rw [finsetSortBits_mem, Finset.mem_insert]
    unfold insertKey
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | rfl) | h)
      · exact Or.inr ((hkeys u).mp (List.mem_of_mem_take h))
      · exact Or.inl rfl
      · exact Or.inr ((hkeys u).mp (List.mem_of_mem_drop h))
    · rintro (rfl | hu)
      · exact Or.inl (Or.inr rfl)
      · have hmem : u ∈ S.map Prod.fst := (hkeys u).mpr hu
        rw [← List.take_append_drop (insertPos S x) (S.map Prod.fst), List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
  exact eq_of_pairwise_lexLt_perm hpw (finsetSortBits_pairwise _) hperm

theorem insertKey_length (S : List (List Bool × List Bool)) (x : List Bool) :
    (insertKey S x).length = S.length + 1 := by
  unfold insertKey
  have hle : insertPos S x ≤ (S.map Prod.fst).length := by
    rw [List.length_map]; exact List.countP_le_length
  simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop,
    List.length_map]
  omega

theorem insertKey_getD_pos (S : List (List Bool × List Bool)) (x : List Bool) :
    (insertKey S x).getD (insertPos S x) [] = x := by
  unfold insertKey
  have hle : insertPos S x ≤ (S.map Prod.fst).length := by
    rw [List.length_map]; exact List.countP_le_length
  have htake_len : ((S.map Prod.fst).take (insertPos S x)).length = insertPos S x := by
    rw [List.length_take, Nat.min_eq_left hle]
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
    List.getElem?_append_right (by omega), htake_len, Nat.sub_self, List.getElem?_cons_zero]
  rfl

theorem insertKey_getD_ne (S : List (List Bool × List Bool)) (x : List Bool) {l : ℕ}
    (hl : l < S.length + 1) (hne : l ≠ insertPos S x) :
    (insertKey S x).getD l [] =
      if l < insertPos S x then (S.getD l ([], [])).1 else (S.getD (l - 1) ([], [])).1 := by
  unfold insertKey
  have hle : insertPos S x ≤ (S.map Prod.fst).length := by
    rw [List.length_map]; exact List.countP_le_length
  have htake_len : ((S.map Prod.fst).take (insertPos S x)).length = insertPos S x := by
    rw [List.length_take, Nat.min_eq_left hle]
  by_cases hlt : l < insertPos S x
  · simp only [hlt, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
      List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt,
      List.getElem?_eq_getElem (by simp at hle ⊢; omega), Option.getD_some, List.getElem_map,
      List.getD_eq_getElem _ _ (by simp at hle; omega)]
  · simp only [hlt, ↓reduceIte]
    have hgt : insertPos S x < l := by omega
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
      List.getElem?_append_right (by omega), htake_len]
    have hsub : l - insertPos S x = (l - insertPos S x - 1) + 1 := by omega
    rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
    have hidx : insertPos S x + (l - insertPos S x - 1) = l - 1 := by omega
    rw [hidx, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]

/-- Pad or truncate a bit string on the right with `false` to exact length `len`. -/
def padBits (w : List Bool) (len : ℕ) : List Bool :=
  w.take len ++ List.replicate (len - w.length) false

theorem length_padBits (w : List Bool) (len : ℕ) : (padBits w len).length = len := by
  simp only [padBits, List.length_append, List.length_take, List.length_replicate]
  omega

theorem take_padBits_of_le {w : List Bool} {k len : ℕ} (h1 : w.length = k) (h2 : k ≤ len) :
    (padBits w len).take k = w := by
  unfold padBits
  rw [List.take_append_of_le_length (by simp [h1, h2]), List.take_take, Nat.min_eq_left h2,
    ← h1, List.take_length]

/-- Fixed-length encoding of an index-witness pair `(j, w)` into `boundIdx + wBound` bits. -/
def encodeIndexCE (boundIdx wBound j : ℕ) (w : List Bool) : List Bool :=
  List.replicate (min j boundIdx) true ++ List.replicate (boundIdx - min j boundIdx) false ++
    padBits w wBound

theorem length_encodeIndexCE (boundIdx wBound j : ℕ) (w : List Bool) :
    (encodeIndexCE boundIdx wBound j w).length = boundIdx + wBound := by
  simp only [encodeIndexCE, List.length_append, List.length_replicate, length_padBits]
  omega

theorem decode_encodeIndexCE_idx {boundIdx wBound j : ℕ} (w : List Bool) (hj : j ≤ boundIdx) :
    ((encodeIndexCE boundIdx wBound j w).take boundIdx).count true = j := by
  unfold encodeIndexCE
  have h1 : (List.replicate (min j boundIdx) true ++
      List.replicate (boundIdx - min j boundIdx) false).length = boundIdx := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [List.take_append_of_le_length h1.ge, List.take_of_length_le h1.le,
    List.count_append, List.count_replicate, List.count_replicate, Nat.min_eq_left hj]
  simp

theorem decode_encodeIndexCE_wit {boundIdx wBound j k : ℕ} {w : List Bool}
    (hw : w.length = k) (hk : k ≤ wBound) :
    ((encodeIndexCE boundIdx wBound j w).drop boundIdx).take k = w := by
  unfold encodeIndexCE
  have h1 : (List.replicate (min j boundIdx) true ++
      List.replicate (boundIdx - min j boundIdx) false).length = boundIdx := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [List.drop_left' h1]
  exact take_padBits_of_le hw hk

/-- Extract chunk `j` of width `cLen` from a flat bit string `x`. -/
def chunkAt (x : List Bool) (cLen j : ℕ) : List Bool :=
  (x.drop (j * cLen)).take cLen

theorem chunkAt_eq (x : List Bool) (cLen j : ℕ) :
    chunkAt x cLen j = (x.drop (j * cLen)).take cLen := by
  rfl

theorem chunkAt_flatten {xs : List (List Bool)} {n j : ℕ}
    (hlen : ∀ u ∈ xs, u.length = n) (hj : j < xs.length) :
    chunkAt xs.flatten n j = xs.getD j [] := by
  unfold chunkAt
  have hpref : (xs.take j).flatten.length = j * n := by
    rw [List.length_flatten, List.map_congr_left (fun u hu => hlen u (List.mem_of_mem_take hu)),
      List.map_const', List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), List.sum_replicate,
      smul_eq_mul]
  have hsplit : xs = xs.take j ++ xs[j] :: xs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j xs]
    congr 1
    exact List.drop_eq_getElem_cons hj
  conv_lhs => rw [hsplit, List.flatten_append, List.flatten_cons]
  rw [List.drop_left' hpref,
    List.take_append_of_le_length (by rw [hlen xs[j] (List.getElem_mem hj)]),
    ← hlen xs[j] (List.getElem_mem hj), List.take_length, List.getD_eq_getElem _ _ hj]

/-- Polynomial-time certificate for `padBits`. -/
theorem computableInPolyTime_padBits {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} {len : α → ℕ}
    (hw : ComputableInPolyTime w enc encBits)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun a => padBits (w a) (len a)) enc encBits := by
  unfold padBits
  have h1 := ComputableInPolyTime.bitsTakeWithInput hw hlen
  have hdiff := ComputableInPolyTime.unary_sub.comp
    (hlen.prod (ComputableInPolyTime.length_bits.comp hw))
  have h2 : ComputableInPolyTime (fun a => List.replicate (len a - (w a).length) false)
      enc encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hdiff (.const false))
  exact ComputableInPolyTime.bitsAppend h1 h2

/-- Polynomial-time certificate for `encodeIndexCE`. -/
theorem computableInPolyTime_encodeIndexCE {α : Type} {enc : α ↪ List Bool}
    {bIdx wBnd j : α → ℕ} {w : α → List Bool}
    (hb : ComputableInPolyTime bIdx enc encUnary)
    (hwB : ComputableInPolyTime wBnd enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => encodeIndexCE (bIdx a) (wBnd a) (j a) (w a)) enc encBits := by
  unfold encodeIndexCE
  have hmin := ComputableInPolyTime.unary_min.comp (hj.prod hb)
  have hrem := ComputableInPolyTime.unary_sub.comp (hb.prod hmin)
  have h1 : ComputableInPolyTime (fun a => List.replicate (min (j a) (bIdx a)) true) enc encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hmin (.const true))
  have h2 : ComputableInPolyTime (fun a => List.replicate (bIdx a - min (j a) (bIdx a)) false)
      enc encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hrem (.const false))
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend h1 h2)
    (computableInPolyTime_padBits hw hwB)

/-- Polynomial-time certificate for `List.flatten` on `List (List Bool)` into raw bits. -/
theorem computableInPolyTime_flattenBits :
    ComputableInPolyTime (fun l : List (List Bool) => l.flatten)
      (encList encBits) encBits := by
  have hstep : ComputableInPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsAppend (.fst _ _) (.snd _ _)
  have hfold := ComputableInPolyTime.foldl' (encA := encBits) (encL := encList encBits)
    (encB := encBits) (step := fun acc w => acc ++ w) .id' (.const []) hstep
    (B := fun l => (encList encBits l).length) PolyBounded.self (by
      intro l i hi
      have hfeq : ∀ (xs : List (List Bool)) (acc : List Bool),
          xs.foldl (fun a w => a ++ w) acc = acc ++ xs.flatten := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons u us ih =>
          intro acc
          simp only [List.foldl_cons, ih, List.flatten_cons, List.append_assoc]
      rw [hfeq, List.nil_append]
      have hle1 : (l.take i).flatten.length ≤ l.flatten.length := by
        conv_rhs => rw [← List.take_append_drop i l]
        rw [List.flatten_append, List.length_append]
        exact Nat.le_add_right _ _
      have hle2 : ∀ xs : List (List Bool), xs.flatten.length ≤ (encList encBits xs).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons u us ih =>
          simp only [List.flatten_cons, List.length_append, encList_cons, length_frame,
            encBits_apply]
          omega
      exact hle1.trans (hle2 l))
  have hfeq : ∀ xs : List (List Bool), xs.foldl (fun a w => a ++ w) [] = xs.flatten := by
    have hgo : ∀ (xs : List (List Bool)) (acc : List Bool),
        xs.foldl (fun a w => a ++ w) acc = acc ++ xs.flatten := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons u us ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.flatten_cons, List.append_assoc]
    intro xs; simpa using hgo xs []
  convert hfold using 1
  funext l; exact (hfeq l).symm

/-- A polynomial-time chunk-decoding scheme splitting an input `x : List Bool` into
`numChunks x` substrings `getChunk x j`, each of length at most `chunkLen x ≤ x.length`. -/
structure ChunkScheme where
  /-- Number of chunks in `x`. -/
  numChunks : List Bool → ℕ
  /-- Upper bound on each chunk's length. -/
  chunkLen : List Bool → ℕ
  /-- The `j`-th chunk extracted from `x`. -/
  getChunk : List Bool → ℕ → List Bool
  /-- `numChunks` is computable in polynomial time in unary. -/
  hnumChunks : ComputableInPolyTime numChunks encBits encUnary
  /-- `chunkLen` is computable in polynomial time in unary. -/
  hchunkLen : ComputableInPolyTime chunkLen encBits encUnary
  /-- `getChunk` is computable in polynomial time. -/
  hgetChunk : ComputableInPolyTime (fun p : List Bool × ℕ => getChunk p.1 p.2)
    (encPair encBits encUnary) encBits
  /-- Every extracted chunk has length at most `chunkLen x`. -/
  hchunk_le : ∀ x j, (getChunk x j).length ≤ chunkLen x
  /-- `chunkLen x` does not exceed `x.length`. -/
  hchunkLen_le : ∀ x, chunkLen x ≤ x.length

/-- Flat chunking scheme from a unary polynomial-time chunk-count function `g(m)`. -/
def flatChunkScheme (g : ℕ → ℕ) (hg : ComputableInPolyTime g encUnary encUnary) : ChunkScheme where
  numChunks x := g x.length
  chunkLen x := x.length / g x.length
  getChunk x j := chunkAt x (x.length / g x.length) j
  hnumChunks := hg.comp ComputableInPolyTime.length_bits
  hchunkLen := computableInPolyTime_unary_div.comp
    (ComputableInPolyTime.length_bits.prod (hg.comp ComputableInPolyTime.length_bits))
  hgetChunk := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hj := ComputableInPolyTime.snd encBits encUnary
    have hcl := computableInPolyTime_unary_div.comp
      ((ComputableInPolyTime.length_bits.comp hx).prod
        (hg.comp (ComputableInPolyTime.length_bits.comp hx)))
    have hoff := ComputableInPolyTime.unary_mul.comp (hj.prod hcl)
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hx hoff) hcl
  hchunk_le x j := by simp [chunkAt]
  hchunkLen_le x := Nat.div_le_self x.length (g x.length)

theorem flatChunkScheme_numChunks (g : ℕ → ℕ) (hg : ComputableInPolyTime g encUnary encUnary)
    (x : List Bool) : (flatChunkScheme g hg).numChunks x = g x.length := by
  rfl

theorem flatChunkScheme_chunkLen (g : ℕ → ℕ) (hg : ComputableInPolyTime g encUnary encUnary)
    (x : List Bool) : (flatChunkScheme g hg).chunkLen x = x.length / g x.length := by
  rfl

theorem flatChunkScheme_getChunk (g : ℕ → ℕ) (hg : ComputableInPolyTime g encUnary encUnary)
    (x : List Bool) (j : ℕ) :
    (flatChunkScheme g hg).getChunk x j = chunkAt x (x.length / g x.length) j := by
  rfl

/-- Tagged chunking scheme for inputs `encPair encUnary encBits (n, flat)` where `n` is explicit
in unary and there are `b n` chunks of width `n`. Used in Section 4 (`Separations`). -/
def taggedChunkScheme (b : ℕ → ℕ) (hb : ComputableInPolyTime b encUnary encUnary) :
    ChunkScheme where
  numChunks x := b ((Decoder.pair Decoder.unary Decoder.bits).decode x).1
  chunkLen x := min ((Decoder.pair Decoder.unary Decoder.bits).decode x).1 x.length
  getChunk x j :=
    let d := (Decoder.pair Decoder.unary Decoder.bits).decode x
    chunkAt d.2 (min d.1 x.length) j
  hnumChunks := hb.comp ((Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.fst')
  hchunkLen := ComputableInPolyTime.unary_min.comp
    (((Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.fst').prod
      ComputableInPolyTime.length_bits)
  hgetChunk := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hj := ComputableInPolyTime.snd encBits encUnary
    have hd := (Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.comp hx
    have hcl := ComputableInPolyTime.unary_min.comp
      (hd.fst'.prod (ComputableInPolyTime.length_bits.comp hx))
    have hoff := ComputableInPolyTime.unary_mul.comp (hj.prod hcl)
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hd.snd' hoff) hcl
  hchunk_le x j := by simp [chunkAt]
  hchunkLen_le x := Nat.min_le_right _ _

theorem taggedChunkScheme_numChunks (b : ℕ → ℕ) (hb : ComputableInPolyTime b encUnary encUnary)
    (x : List Bool) :
    (taggedChunkScheme b hb).numChunks x =
      b ((Decoder.pair Decoder.unary Decoder.bits).decode x).1 := by
  rfl

theorem taggedChunkScheme_chunkLen (b : ℕ → ℕ) (hb : ComputableInPolyTime b encUnary encUnary)
    (x : List Bool) :
    (taggedChunkScheme b hb).chunkLen x =
      min ((Decoder.pair Decoder.unary Decoder.bits).decode x).1 x.length := by
  rfl

theorem taggedChunkScheme_getChunk (b : ℕ → ℕ) (hb : ComputableInPolyTime b encUnary encUnary)
    (x : List Bool) (j : ℕ) :
    (taggedChunkScheme b hb).getChunk x j =
      let d := (Decoder.pair Decoder.unary Decoder.bits).decode x
      chunkAt d.2 (min d.1 x.length) j := by
  rfl

/-! ### Shared advice encoding and polynomial length bound for Student--Teacher covers -/

/-- Advice encoding for `(Qrem, Ss)` where `Qrem` and each `S ∈ Ss` are lists of `(u, witness)`
pairs. -/
abbrev stAdviceEnc :
    (List (List Bool × List Bool) × List (List (List Bool × List Bool))) ↪ List Bool :=
  encPair (encList (encPair encBits encBits)) (encList (encList (encPair encBits encBits)))

/-- Polynomial-time total decoder for `stAdviceEnc`. -/
def stAdviceDecoder : Decoder stAdviceEnc :=
  Decoder.pair (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))
    (Decoder.list (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)))

/-- Helper proving that encoding a greedy cover `(Qrem, Ss)` of `n`-bit strings and `pL(n)`-bit
witnesses produces polynomially bounded advice. -/
theorem stAdvice_polynomiallyBounded (pL : Polynomial ℕ) (N₀ : ℕ) (p : ℕ → ℕ)
    (hp_poly : PolynomiallyBounded p)
    (advData : ℕ → List (List Bool × List Bool) × List (List (List Bool × List Bool)))
    (hadv_large : ∀ n ≥ N₀,
      (advData n).1.length < p n ∧
      (∀ q ∈ (advData n).1, q.1.length = n ∧ q.2.length = pL.eval n) ∧
      (advData n).2.length ≤ n * p n ∧
      (∀ S ∈ (advData n).2, S.length ≤ p n ∧
        ∀ q ∈ S, q.1.length = n ∧ q.2.length = pL.eval n)) :
    PolynomiallyBounded (fun n => (stAdviceEnc (advData n)).length) := by
  obtain ⟨cp, dp, hcp⟩ := polynomiallyBounded_iff_le.mp hp_poly
  have hpairLen : ∀ n (l : List (List Bool × List Bool)),
      (∀ q ∈ l, q.1.length = n ∧ q.2.length = pL.eval n) →
      (encList (encPair encBits encBits) l).length ≤
        l.length * (2 * (2 * n + 1 + pL.eval n) + 1) := by
    intro n l hl
    rw [length_encList]
    have hel : ∀ q ∈ l,
        2 * (encPair encBits encBits q).length + 1 ≤ 2 * (2 * n + 1 + pL.eval n) + 1 := by
      intro q hq
      have hq' := hl q hq
      simp only [length_encPair, encBits_apply, hq'.1, hq'.2]
      exact le_rfl
    calc (l.map fun q => 2 * (encPair encBits encBits q).length + 1).sum
        ≤ (l.map fun _ => 2 * (2 * n + 1 + pL.eval n) + 1).sum :=
          List.sum_le_sum fun q hq => hel q hq
      _ = l.length * (2 * (2 * n + 1 + pL.eval n) + 1) := by
          simp [List.map_const', List.sum_replicate, smul_eq_mul]
  let Csmall : ℕ := (Finset.range N₀).sup (fun n => (stAdviceEnc (advData n)).length)
  have hB_poly : PolynomiallyBounded (fun n =>
      (2 * ((cp * (n + 1) ^ dp) * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1 +
        (n * (cp * (n + 1) ^ dp)) *
          (2 * ((cp * (n + 1) ^ dp) * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1)) + Csmall) := by
    fun_prop
  refine PolynomiallyBounded.mono_of_le hB_poly fun n => ?_
  by_cases hn : n ≥ N₀
  · obtain ⟨hQlen, hQel, hSlen, hSel⟩ := hadv_large n hn
    simp only [stAdviceEnc, length_encPair]
    have hQ1 := hpairLen n (advData n).1 hQel
    have hpn_le : p n ≤ cp * (n + 1) ^ dp := hcp n
    have hQ2 : (advData n).1.length * (2 * (2 * n + 1 + pL.eval n) + 1) ≤
        (cp * (n + 1) ^ dp) * (2 * (2 * n + 1 + pL.eval n) + 1) :=
      Nat.mul_le_mul_right _ ((Nat.le_of_lt hQlen).trans hpn_le)
    have hQ := hQ1.trans hQ2
    have hS1 : (encList (encList (encPair encBits encBits)) (advData n).2).length ≤
        (n * p n) * (2 * (p n * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1) := by
      rw [length_encList]
      have hel : ∀ S ∈ (advData n).2,
          2 * (encList (encPair encBits encBits) S).length + 1 ≤
            2 * (p n * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1 := by
        intro S hS
        have h1 := hpairLen n S (hSel S hS).2
        have h2 := h1.trans (Nat.mul_le_mul_right _ (hSel S hS).1)
        omega
      calc ((advData n).2.map fun S =>
            2 * (encList (encPair encBits encBits) S).length + 1).sum
          ≤ ((advData n).2.map fun _ =>
              2 * (p n * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1).sum :=
            List.sum_le_sum fun S hS => hel S hS
        _ = (advData n).2.length * (2 * (p n * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1) := by
            simp [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ (n * p n) * (2 * (p n * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1) :=
            Nat.mul_le_mul_right _ hSlen
    have hS2 : (n * p n) * (2 * (p n * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1) ≤
        (n * (cp * (n + 1) ^ dp)) *
          (2 * ((cp * (n + 1) ^ dp) * (2 * (2 * n + 1 + pL.eval n) + 1)) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left n hpn_le)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpn_le)) 1)
    have hS := hS1.trans hS2
    omega
  · have hlt : n < N₀ := by omega
    have hle : (stAdviceEnc (advData n)).length ≤ Csmall :=
      Finset.le_sup (f := fun m => (stAdviceEnc (advData m)).length) (Finset.mem_range.mpr hlt)
    exact hle.trans (Nat.le_add_left _ _)

end Papers.arxiv_2602_19934
