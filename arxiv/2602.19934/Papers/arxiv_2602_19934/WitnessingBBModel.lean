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

public import Papers.arxiv_2602_19934.WitnessingBBCons
public import Papers.arxiv_2602_19934.StudentTeacherBase
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Languages.Probabilistic.Semantics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard Models, Growth Bounds, and Memoized Evaluator for `PV_{i+1}(∥, α, b)`

This module provides the standard `ℕ`-model semantics, polynomial output-size bounds, and
post-order memoized Student evaluator for `PVParLang i`-terms used by `WitnessingBBProtocol`:

* `pvParReadFn`, `pvParNatStructure`, `pvParNatStructure_reduct_eq`, `pvParNatStructure_models`.
* `oracle_polyBounded_length`, `pvFunc_size_poly_bound`, `hasSquarePolyDoubling_comp_poly`,
  `pvParTerm_size_poly_bound`.
* `cacheLookup` and `computableInPolyTime_cacheLookup`.
* `parRounds`, `evalParTerm`, `queryParTermAt`, `parStudentRound`, `dispatchRounds`, `parStudent`,
  history-prefix congruence (`evalParTerm_hist_congr`, `queryParTermAt_hist_congr`), and oracle
  polynomial-time certificates (`evalParTerm_computable`, `queryParTermAt_computable`,
  `parStudentRound_computable`, `parStudent_computable`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Standard `ℕ`-models of `PVParTheory` -/

/-- Standard `ℕ`-interpretation of `Read_c(l, x)` for oracle function `αFn`. -/
@[expose]
def pvParReadFn (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) (c l x : ℕ) : ℕ :=
  if pvSeqIsFn l = 1 ∧ pvSeqLenFn l ≤ pvBoundPowFn b c x then
    pvSeqEncode ((pvSeqDecode l).map fun entry => αFn (pvFstFn entry) (pvSndFn entry))
  else 0

theorem pvParReadFn_of_valid (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) (c l x : ℕ)
    (h : pvSeqIsFn l = 1 ∧ pvSeqLenFn l ≤ pvBoundPowFn b c x) :
    pvParReadFn b αFn c l x =
      pvSeqEncode ((pvSeqDecode l).map fun entry => αFn (pvFstFn entry) (pvSndFn entry)) := by
  simp only [pvParReadFn, h, and_self, ↓reduceIte]

theorem pvParReadFn_of_not_valid (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) (c l x : ℕ)
    (h : ¬(pvSeqIsFn l = 1 ∧ pvSeqLenFn l ≤ pvBoundPowFn b c x)) :
    pvParReadFn b αFn c l x = 0 := by
  simp only [pvParReadFn, h, ↓reduceIte]

/-- Standard `PVParLang i`-structure on `ℕ` interpreting `PV_{i+1}` symbols standardly, `α` by
`αFn`, and `Read_c` by `pvParReadFn b αFn c`. -/
@[expose, instance_reducible]
def pvParNatStructure (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) : (PVParLang i).Structure ℕ where
  funMap
    | .pv f, v => f.fn v
    | .alpha, v => αFn (v 0) (v 1)
    | .read c, v => pvParReadFn b αFn c (v 0) (v 1)
  RelMap
    | .le, v => v 0 ≤ v 1

theorem pvParNatStructure_reduct_eq (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) :
    @LHom.reduct (PVLang i) (PVParLang i) (pvToParHom i) ℕ (pvParNatStructure i b αFn) =
      pvNatStructure i := by
  ext k f v
  · exact (pvNatStructure_funMap f v).symm
  · cases f; exact (pvNatStructure_relMap_le v).symm

theorem pvParNatStructure_models {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    {tBound : PVFunc i 2} {αFn : ℕ → ℕ → ℕ}
    (hα : ∀ x y : ℕ, αFn x y ≤ tBound.fn ![x, y]) :
    @Theory.Model (PVParLang i) ℕ (pvParNatStructure i b αFn) (PVParTheory i b hb tBound) := by
  let _ : (PVParLang i).Structure ℕ := pvParNatStructure i b αFn
  have hfun0 : ∀ {k} (f : PVFunc 0 k) (v : Fin k → ℕ),
      Structure.funMap (L := PVParLang i) ((pv0ToParHom i).onFunction f) v = f.fn v := by
    intro k f v
    rw [pv0ToParHom_onFunction]
    exact pvFuncLift_fn (Nat.zero_le i) f v
  have hrel : ∀ v : Fin 2 → ℕ,
      Structure.RelMap (L := PVParLang i) PVRel.le v ↔ v 0 ≤ v 1 := fun _ => Iff.rfl
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with (hTPV | hRead) | hAlpha
  · rcases hTPV with ⟨τ, hτ, rfl⟩
    let _ : (PVLang i).Structure ℕ := (pvToParHom i).reduct ℕ
    rw [(pvToParHom i).realize_onSentence (M := ℕ)]
    change @Sentence.Realize (PVLang i) ℕ ((pvToParHom i).reduct ℕ) τ
    rw [pvParNatStructure_reduct_eq]
    exact hτ.2
  · rcases hRead with ⟨c, rfl | rfl | rfl⟩
    · rw [realize_pvReadAxiom1]
      intro l x his hlen
      simp only [hfun0, hrel, pvSeqIs_fn, pvSeqLen_fn, pvBoundPow_fn, pvOne_fn] at his hlen ⊢
      change pvSeqIsFn (pvParReadFn b αFn c l x) = 1 ∧
        pvSeqLenFn (pvParReadFn b αFn c l x) = pvSeqLenFn l
      rw [pvParReadFn_of_valid b αFn c l x ⟨his, hlen⟩]
      exact ⟨pvSeqIsFn_encode _, by rw [pvSeqLenFn_encode, List.length_map, pvSeqLenFn_eq]⟩
    · rw [realize_pvReadAxiom2]
      intro l x j his hlen hj
      simp only [hfun0, hrel, pvSeqIs_fn, pvSeqLen_fn, pvSeqGet_fn, pvBoundPow_fn, pvOne_fn,
        pvFst_fn, pvSnd_fn] at his hlen hj ⊢
      have hjlt : j < (pvSeqDecode l).length :=
        lt_of_le_of_ne (by simpa [pvSeqLenFn_eq] using hj.1) (by simpa [pvSeqLenFn_eq] using hj.2)
      change pvSeqGetFn (pvParReadFn b αFn c l x) j =
        αFn (pvFstFn (pvSeqGetFn l j)) (pvSndFn (pvSeqGetFn l j))
      rw [pvParReadFn_of_valid b αFn c l x ⟨his, hlen⟩, pvSeqGetFn_encode,
        List.getD_eq_getElem _ _ (by simp [hjlt]), List.getElem_map, pvSeqGetFn_eq,
        List.getD_eq_getElem _ _ hjlt]
    · rw [realize_pvReadAxiom3]
      intro l x hbad
      simp only [hfun0, hrel, pvSeqIs_fn, pvSeqLen_fn, pvBoundPow_fn, pvOne_fn,
        pvZero_fn] at hbad ⊢
      change pvParReadFn b αFn c l x = 0
      exact pvParReadFn_of_not_valid b αFn c l x hbad
  · rw [Set.mem_singleton_iff] at hAlpha
    subst hAlpha
    rw [realize_pvAlphaBoundAxiom]
    exact hα

/-! ### Polynomial output-length bounds and square polynomial doubling -/

private theorem runWith_deterministic_interpret {A : Set (List Bool)} {β : Type}
    (c : WordQueryComp Unit β) :
    ProbOracleComp.runWith (fun q (_ : Unit) => PMF.pure (languageOracle A q, ()))
      (OracleComp.interpret ProbOracleComp.query c) () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle A) c, ()) := by
  induction c using OracleComp.induction with
  | pure b =>
    simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure]
    rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query]
    exact ih (languageOracle A q)

/-- Every oracle polynomial-time function has polynomially bounded encoded output length. -/
theorem oracle_polyBounded_length {α β : Type} {A : Set (List Bool)}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTimeWithOracle A f encIn encOut) :
    ∃ c d : ℕ, ∀ a : α, (encOut (f a)).length ≤ c * ((encIn a).length + 1) ^ d := by
  obtain ⟨prog, hppt, hspec⟩ := hf
  obtain ⟨c, d, hlen⟩ := hppt.length_le
  refine ⟨c, d, fun a => ?_⟩
  have hrun := runWith_deterministic_interpret (A := A) (prog a)
  rw [hspec a] at hrun
  have hmem : (f a, ()) ∈ (ProbOracleComp.runWith
      (fun q (_ : Unit) => PMF.pure (languageOracle A q, ()))
      (OracleComp.interpret ProbOracleComp.query (prog a)) ()).support := by
    rw [hrun]
    simp
  exact hlen a Unit (fun q (_ : Unit) => PMF.pure (languageOracle A q, ())) () () (f a) hmem

private theorem length_encFinVec_nat_le {k : ℕ} (v : Fin k → ℕ) :
    (encFinVec encNat k v).length ≤ 2 * (∑ j : Fin k, (v j).size) + k := by
  rw [encFinVec_apply, length_encList]
  have hsum : ((List.ofFn v).map (fun a => 2 * (encNat a).length + 1)).sum =
      ∑ j : Fin k, (2 * (v j).size + 1) := by
    rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [encNat_apply, Nat.size_eq_bits_len]
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- Every `PVFunc i k` symbol has output bit-size polynomially bounded in its input bit-sizes. -/
theorem pvFunc_size_poly_bound {i k : ℕ} (f : PVFunc i k) :
    ∃ C D : ℕ, ∀ v : Fin k → ℕ,
      (f.fn v).size ≤ C * (∑ j : Fin k, (v j).size + 1) ^ D := by
  obtain ⟨c, d, hlen⟩ := oracle_polyBounded_length f.computable
  refine ⟨c * (2 + k) ^ d, d, fun v => ?_⟩
  have h1 := hlen v
  rw [encNat_apply, Nat.size_eq_bits_len] at h1
  have h2 : (encFinVec encNat k v).length + 1 ≤ (2 + k) * (∑ j : Fin k, (v j).size + 1) := by
    have hv := length_encFinVec_nat_le v
    have h0 : 0 ≤ k * ∑ j : Fin k, (v j).size := Nat.zero_le _
    nlinarith
  calc (f.fn v).size ≤ c * ((encFinVec encNat k v).length + 1) ^ d := h1
    _ ≤ c * ((2 + k) * (∑ j : Fin k, (v j).size + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)
    _ = c * (2 + k) ^ d * (∑ j : Fin k, (v j).size + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- Under `HasSquarePolyDoubling b`, composing monotone `b` with any polynomial in `n` is bounded
by a polynomial in `b n + 1` for all `n : ℕ`. -/
theorem hasSquarePolyDoubling_comp_poly {b : ℕ → ℕ} (hmono : Monotone b)
    (hsq : HasSquarePolyDoubling b) (C D : ℕ) :
    ∃ M E : ℕ, ∀ n : ℕ, b (C * (n + 1) ^ D) + 1 ≤ M * (b n + 1) ^ E := by
  obtain ⟨k₀, hk₀, n₀, hn₀⟩ := hsq.exists_exp
  have hiter : ∀ r n, n ≥ n₀ → b (n ^ (2 ^ r)) ≤ b n ^ (k₀ ^ r) := by
    intro r
    induction r with
    | zero => intro n _; simp
    | succ r ih =>
      intro n hn
      have hge : n ^ (2 ^ r) ≥ n₀ := by
        rcases eq_or_ne n 0 with rfl | hne
        · have hn0 : n₀ = 0 := by omega
          rw [hn0]; exact Nat.zero_le _
        · exact le_trans hn (Nat.le_self_pow (by positivity) n)
      calc b (n ^ (2 ^ (r + 1)))
          = b ((n ^ (2 ^ r)) ^ 2) := by rw [← pow_mul, pow_succ]
        _ ≤ b (n ^ (2 ^ r)) ^ k₀ := hn₀ _ hge
        _ ≤ (b n ^ (k₀ ^ r)) ^ k₀ := Nat.pow_le_pow_left (ih n hn) k₀
        _ = b n ^ (k₀ ^ (r + 1)) := by rw [← pow_mul, pow_succ]
  let r := D + 1
  have hr : D + 1 ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  let N₁ := max n₀ (max (C * 2 ^ D) 2)
  refine ⟨max 2 (b (C * (N₁ + 1) ^ D) + 1), k₀ ^ r, fun n => ?_⟩
  by_cases hsmall : n < N₁
  · have hle : b (C * (n + 1) ^ D) + 1 ≤ b (C * (N₁ + 1) ^ D) + 1 :=
      Nat.add_le_add_right (hmono (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D))) 1
    have hpow : 1 ≤ (b n + 1) ^ (k₀ ^ r) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc b (C * (n + 1) ^ D) + 1 ≤ b (C * (N₁ + 1) ^ D) + 1 := hle
      _ ≤ max 2 (b (C * (N₁ + 1) ^ D) + 1) := le_max_right _ _
      _ = max 2 (b (C * (N₁ + 1) ^ D) + 1) * 1 := (mul_one _).symm
      _ ≤ max 2 (b (C * (N₁ + 1) ^ D) + 1) * (b n + 1) ^ (k₀ ^ r) := Nat.mul_le_mul_left _ hpow
  · push Not at hsmall
    have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hsmall
    have hn_C : C * 2 ^ D ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hsmall)
    have hn_2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsmall)
    have harg : C * (n + 1) ^ D ≤ n ^ (2 ^ r) := by
      have h1 : (n + 1) ^ D ≤ (2 * n) ^ D := Nat.pow_le_pow_left (by omega) D
      have h2 : C * (n + 1) ^ D ≤ C * 2 ^ D * n ^ D := by
        calc C * (n + 1) ^ D ≤ C * (2 * n) ^ D := Nat.mul_le_mul_left C h1
          _ = C * 2 ^ D * n ^ D := by rw [mul_pow, mul_assoc]
      calc C * (n + 1) ^ D ≤ C * 2 ^ D * n ^ D := h2
        _ ≤ n * n ^ D := Nat.mul_le_mul_right _ hn_C
        _ = n ^ (D + 1) := by rw [pow_succ']
        _ ≤ n ^ (2 ^ r) := Nat.pow_le_pow_right (by omega) hr
    have hb : b (C * (n + 1) ^ D) ≤ b n ^ (k₀ ^ r) := (hmono harg).trans (hiter r n hn_n0)
    have hpow_le : b n ^ (k₀ ^ r) ≤ (b n + 1) ^ (k₀ ^ r) :=
      Nat.pow_le_pow_left (Nat.le_succ _) _
    have hpow_pos : 1 ≤ (b n + 1) ^ (k₀ ^ r) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc b (C * (n + 1) ^ D) + 1 ≤ (b n + 1) ^ (k₀ ^ r) + (b n + 1) ^ (k₀ ^ r) := by omega
      _ = 2 * (b n + 1) ^ (k₀ ^ r) := by ring
      _ ≤ max 2 (b (C * (N₁ + 1) ^ D) + 1) * (b n + 1) ^ (k₀ ^ r) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)

private theorem length_encList_nat_le {l : List ℕ} {B : ℕ} (hB : ∀ a ∈ l, a.size ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  have hmap : (l.map fun a => 2 * (encNat a).length + 1) = l.map fun a => 2 * a.size + 1 :=
    List.map_congr_left fun a _ => by simp [encNat_apply, Nat.size_eq_bits_len]
  rw [hmap]; clear hmap
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : a.size ≤ B := hB a (List.mem_cons_self ..)
    have hl := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

private theorem pvSeqEncode_size_poly :
    ∃ cE dE : ℕ, ∀ l : List ℕ,
      (pvSeqEncode l).size ≤ cE * ((encList encNat l).length + 1) ^ dE := by
  obtain ⟨cE, dE, hE⟩ :=
    oracle_polyBounded_length (computableInPolyTime_pvSeqEncode.computableInPolyTimeWithOracle ∅)
  refine ⟨cE, dE, fun l => ?_⟩
  simpa [encNat_apply, Nat.size_eq_bits_len] using hE l

private theorem pvSeqDecode_elem_size_poly :
    ∃ cD dD : ℕ, ∀ l e : ℕ, e ∈ pvSeqDecode l → e.size ≤ cD * (l.size + 1) ^ dD := by
  obtain ⟨cD, dD, hD⟩ :=
    oracle_polyBounded_length (computableInPolyTime_pvSeqDecode.computableInPolyTimeWithOracle ∅)
  refine ⟨cD, dD, fun l e he => ?_⟩
  have h1 : e.size ≤ ((pvSeqDecode l).map fun a => (encNat a).length).sum := by
    have hmem : (encNat e).length ∈ (pvSeqDecode l).map fun a => (encNat a).length :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    simpa [encNat_apply, Nat.size_eq_bits_len] using List.le_sum_of_mem hmem
  have h2 := sum_length_le_length_encList encNat (pvSeqDecode l)
  have h3 := hD l
  rw [encNat_apply, Nat.size_eq_bits_len] at h3
  exact h1.trans (h2.trans h3)

/-- Every unary `PVParLang i`-term evaluated in `pvParNatStructure i b αFn` (for any `tBound`-
bounded oracle `αFn`) has output bit-size polynomially bounded in `x.size`, uniformly in `αFn`. -/
theorem pvParTerm_size_poly_bound {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) (s : (PVParLang i).Term (Fin 1)) :
    ∃ C D : ℕ, ∀ (αFn : ℕ → ℕ → ℕ), (∀ u v, αFn u v ≤ tBound.fn ![u, v]) →
      ∀ x : ℕ,
        (@Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1) ![x] s).size ≤
          C * (x.size + 1) ^ D := by
  obtain ⟨cT, dT, hT⟩ := pvFunc_size_poly_bound tBound
  obtain ⟨cF, dF, hF⟩ := pvFunc_size_poly_bound (pvFst 0)
  obtain ⟨cS, dS, hS⟩ := pvFunc_size_poly_bound (pvSnd 0)
  obtain ⟨cE, dE, hE⟩ := pvSeqEncode_size_poly
  obtain ⟨cD, dD, hD⟩ := pvSeqDecode_elem_size_poly
  induction s with
  | var a =>
    refine ⟨1, 1, fun _ _ x => ?_⟩
    fin_cases a
    simp [Term.realize]
  | func f ts ih =>
    cases f with
    | pv g =>
      rename_i k
      obtain ⟨cG, dG, hG⟩ := pvFunc_size_poly_bound g
      choose Cs Ds hCD using ih
      let Cmax := ∑ j : Fin k, Cs j
      let Dmax := Finset.univ.sup Ds
      refine ⟨cG * (Cmax + 1) ^ dG, Dmax * dG, fun αFn hα x => ?_⟩
      let _ : (PVParLang i).Structure ℕ := pvParNatStructure i b αFn
      have hsum : ∑ j : Fin k, ((ts j).realize ![x]).size ≤ Cmax * (x.size + 1) ^ Dmax := by
        calc ∑ j : Fin k, ((ts j).realize ![x]).size
            ≤ ∑ j : Fin k, Cs j * (x.size + 1) ^ Ds j := Finset.sum_le_sum fun j _ => hCD j αFn hα x
          _ ≤ ∑ j : Fin k, Cs j * (x.size + 1) ^ Dmax :=
              Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos _)
                  (Finset.le_sup (f := Ds) (Finset.mem_univ j)))
          _ = Cmax * (x.size + 1) ^ Dmax := (Finset.sum_mul _ _ _).symm
      have harg : ∑ j : Fin k, ((ts j).realize ![x]).size + 1 ≤
          (Cmax + 1) * (x.size + 1) ^ Dmax := by
        have hpos : 1 ≤ (x.size + 1) ^ Dmax := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      calc (g.fn fun j => (ts j).realize ![x]).size
          ≤ cG * (∑ j : Fin k, ((ts j).realize ![x]).size + 1) ^ dG := hG _
        _ ≤ cG * ((Cmax + 1) * (x.size + 1) ^ Dmax) ^ dG :=
            Nat.mul_le_mul_left cG (Nat.pow_le_pow_left harg dG)
        _ = cG * (Cmax + 1) ^ dG * (x.size + 1) ^ (Dmax * dG) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
    | alpha =>
      obtain ⟨C0, D0, h0⟩ := ih 0
      obtain ⟨C1, D1, h1⟩ := ih 1
      let Dmax := max D0 D1
      let Csum := C0 + C1 + 1
      refine ⟨cT * Csum ^ dT, Dmax * dT, fun αFn hα x => ?_⟩
      let _ : (PVParLang i).Structure ℕ := pvParNatStructure i b αFn
      have hle : αFn ((ts 0).realize ![x]) ((ts 1).realize ![x]) ≤
          tBound.fn ![(ts 0).realize ![x], (ts 1).realize ![x] ] := hα _ _
      have hs0 : ((ts 0).realize ![x]).size ≤ C0 * (x.size + 1) ^ Dmax :=
        (h0 αFn hα x).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hs1 : ((ts 1).realize ![x]).size ≤ C1 * (x.size + 1) ^ Dmax :=
        (h1 αFn hα x).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have harg : ∑ j : Fin 2, (![(ts 0).realize ![x], (ts 1).realize ![x] ] j).size + 1 ≤
          Csum * (x.size + 1) ^ Dmax := by
        rw [Fin.sum_univ_two]
        have hpos : 1 ≤ (x.size + 1) ^ Dmax := Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        dsimp only [Csum]; nlinarith
      calc (αFn ((ts 0).realize ![x]) ((ts 1).realize ![x])).size
          ≤ (tBound.fn ![(ts 0).realize ![x], (ts 1).realize ![x] ]).size := Nat.size_le_size hle
        _ ≤ cT * (∑ j : Fin 2, (![(ts 0).realize ![x], (ts 1).realize ![x] ] j).size + 1) ^ dT :=
            hT _
        _ ≤ cT * (Csum * (x.size + 1) ^ Dmax) ^ dT :=
            Nat.mul_le_mul_left cT (Nat.pow_le_pow_left harg dT)
        _ = cT * Csum ^ dT * (x.size + 1) ^ (Dmax * dT) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
    | read c =>
      obtain ⟨C0, D0, h0⟩ := ih 0
      obtain ⟨C1, D1, h1⟩ := ih 1
      let Dmax := max D0 D1
      let Ce := cD * (C0 + 1) ^ dD + 1
      let De := Dmax * dD
      let df := max dF dS
      let Cpair := (cF + cS) * Ce ^ df + 1
      let Dpair := De * df
      let Bconst := 2 * cT * Cpair ^ dT + 2
      let Bexp := Dpair * dT
      let Lconst := (C1 + 1) ^ c * Bconst
      let Lexp := Dmax * c + Bexp
      refine ⟨cE * Lconst ^ dE, Lexp * dE, fun αFn hα x => ?_⟩
      let _ : (PVParLang i).Structure ℕ := pvParNatStructure i b αFn
      change (pvParReadFn b αFn c ((ts 0).realize ![x]) ((ts 1).realize ![x])).size ≤ _
      unfold pvParReadFn
      split_ifs with hcond
      · obtain ⟨_, hlen⟩ := hcond
        rw [pvSeqLenFn_eq, pvBoundPowFn_eq] at hlen
        have hs0 : ((ts 0).realize ![x]).size ≤ C0 * (x.size + 1) ^ Dmax :=
          (h0 αFn hα x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
        have hs1 : ((ts 1).realize ![x]).size ≤ C1 * (x.size + 1) ^ Dmax :=
          (h1 αFn hα x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
        have hposD : 1 ≤ (x.size + 1) ^ Dmax := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hlen_le : (pvSeqDecode ((ts 0).realize ![x])).length ≤
            (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) := by
          have hb_le : b.fn ![((ts 1).realize ![x]).size] ≤ ((ts 1).realize ![x]).size :=
            hb.le_id _
          have hstep : b.fn ![((ts 1).realize ![x]).size] + 1 ≤ (C1 + 1) * (x.size + 1) ^ Dmax := by
            nlinarith
          calc (pvSeqDecode ((ts 0).realize ![x])).length
              ≤ (b.fn ![((ts 1).realize ![x]).size] + 1) ^ c := hlen
            _ ≤ ((C1 + 1) * (x.size + 1) ^ Dmax) ^ c := Nat.pow_le_pow_left hstep c
            _ = (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) := by rw [mul_pow, ← pow_mul]
        have hElem : ∀ a ∈ (pvSeqDecode ((ts 0).realize ![x])).map
            (fun e => αFn (pvFstFn e) (pvSndFn e)),
            a.size ≤ cT * Cpair ^ dT * (x.size + 1) ^ Bexp := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
          have hes : e.size ≤ cD * (((ts 0).realize ![x]).size + 1) ^ dD := hD _ e he
          have h01 : ((ts 0).realize ![x]).size + 1 ≤ (C0 + 1) * (x.size + 1) ^ Dmax := by nlinarith
          have hposDe : 1 ≤ (x.size + 1) ^ De := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have he1 : e.size + 1 ≤ Ce * (x.size + 1) ^ De := by
            have h1' : e.size ≤ cD * (C0 + 1) ^ dD * (x.size + 1) ^ De := by
              calc e.size ≤ cD * (((ts 0).realize ![x]).size + 1) ^ dD := hes
                _ ≤ cD * ((C0 + 1) * (x.size + 1) ^ Dmax) ^ dD :=
                    Nat.mul_le_mul_left cD (Nat.pow_le_pow_left h01 dD)
                _ = cD * (C0 + 1) ^ dD * (x.size + 1) ^ De := by
                    rw [mul_pow, ← pow_mul, mul_assoc]
            dsimp only [Ce]; nlinarith
          have hbasePos : 1 ≤ Ce * (x.size + 1) ^ De :=
            Nat.mul_pos (by dsimp only [Ce]; omega) hposDe
          have hf1 : (pvFstFn e).size ≤ cF * Ce ^ df * (x.size + 1) ^ Dpair := by
            have := hF ![e]
            rw [pvFst_fn, Fin.sum_univ_one] at this
            calc (pvFstFn e).size ≤ cF * (e.size + 1) ^ dF := this
              _ ≤ cF * (Ce * (x.size + 1) ^ De) ^ dF :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he1 dF)
              _ ≤ cF * (Ce * (x.size + 1) ^ De) ^ df :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbasePos (le_max_left _ _))
              _ = cF * Ce ^ df * (x.size + 1) ^ Dpair := by
                  dsimp only [Dpair, De]; rw [mul_pow, ← pow_mul]; ring
          have hs1' : (pvSndFn e).size ≤ cS * Ce ^ df * (x.size + 1) ^ Dpair := by
            have := hS ![e]
            rw [pvSnd_fn, Fin.sum_univ_one] at this
            calc (pvSndFn e).size ≤ cS * (e.size + 1) ^ dS := this
              _ ≤ cS * (Ce * (x.size + 1) ^ De) ^ dS :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he1 dS)
              _ ≤ cS * (Ce * (x.size + 1) ^ De) ^ df :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbasePos (le_max_right _ _))
              _ = cS * Ce ^ df * (x.size + 1) ^ Dpair := by
                  dsimp only [Dpair, De]; rw [mul_pow, ← pow_mul]; ring
          have hposP : 1 ≤ (x.size + 1) ^ Dpair := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have harg : ∑ j : Fin 2, (![pvFstFn e, pvSndFn e] j).size + 1 ≤
              Cpair * (x.size + 1) ^ Dpair := by
            rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            calc (pvFstFn e).size + (pvSndFn e).size + 1
                ≤ cF * Ce ^ df * (x.size + 1) ^ Dpair +
                  cS * Ce ^ df * (x.size + 1) ^ Dpair + (x.size + 1) ^ Dpair := by omega
              _ = Cpair * (x.size + 1) ^ Dpair := by dsimp only [Cpair]; ring
          calc (αFn (pvFstFn e) (pvSndFn e)).size
              ≤ (tBound.fn ![pvFstFn e, pvSndFn e]).size := Nat.size_le_size (hα _ _)
            _ ≤ cT * (∑ j : Fin 2, (![pvFstFn e, pvSndFn e] j).size + 1) ^ dT := hT _
            _ ≤ cT * (Cpair * (x.size + 1) ^ Dpair) ^ dT :=
                Nat.mul_le_mul_left cT (Nat.pow_le_pow_left harg dT)
            _ = cT * Cpair ^ dT * (x.size + 1) ^ Bexp := by
                dsimp only [Bexp, Dpair, De]; rw [mul_pow, ← pow_mul]; ring
        have hlist := length_encList_nat_le hElem
        rw [List.length_map] at hlist
        have hposB : 1 ≤ (x.size + 1) ^ Bexp := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hposL : 1 ≤ (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) :=
          Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
        have h2B : 2 * (cT * Cpair ^ dT * (x.size + 1) ^ Bexp) + 1 + 1 ≤
            Bconst * (x.size + 1) ^ Bexp := by
          dsimp only [Bconst]; nlinarith
        have hinner : (encList encNat ((pvSeqDecode ((ts 0).realize ![x])).map
            (fun e => αFn (pvFstFn e) (pvSndFn e)))).length + 1 ≤
            Lconst * (x.size + 1) ^ Lexp := by
          calc _ ≤ (pvSeqDecode ((ts 0).realize ![x])).length *
                  (2 * (cT * Cpair ^ dT * (x.size + 1) ^ Bexp) + 1) + 1 :=
                  Nat.add_le_add_right hlist 1
            _ ≤ (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) *
                  (2 * (cT * Cpair ^ dT * (x.size + 1) ^ Bexp) + 1) +
                (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) * 1 := by
                have := Nat.mul_le_mul_right (2 * (cT * Cpair ^ dT * (x.size + 1) ^ Bexp) + 1)
                  hlen_le
                omega
            _ = (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) *
                  (2 * (cT * Cpair ^ dT * (x.size + 1) ^ Bexp) + 1 + 1) := by ring
            _ ≤ (C1 + 1) ^ c * (x.size + 1) ^ (Dmax * c) * (Bconst * (x.size + 1) ^ Bexp) :=
                Nat.mul_le_mul_left _ h2B
            _ = Lconst * (x.size + 1) ^ Lexp := by
                dsimp only [Lconst, Lexp]; rw [pow_add]; ring
        calc (pvSeqEncode _).size ≤ cE * ((encList encNat _).length + 1) ^ dE := hE _
          _ ≤ cE * (Lconst * (x.size + 1) ^ Lexp) ^ dE :=
              Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hinner dE)
          _ = cE * Lconst ^ dE * (x.size + 1) ^ (Lexp * dE) := by
              rw [mul_pow, ← pow_mul, mul_assoc]
      · simp

/-! ### Memoized cache and post-order Student--Teacher compiler -/

/-- First-occurrence lookup in an association list `cache : List (ℕ × ℕ)`. -/
def cacheLookup (cache : List (ℕ × ℕ)) (v : ℕ) : Option ℕ :=
  (cache.find? (fun p => decide (p.1 = v))).map Prod.snd

theorem cacheLookup_append_of_some {c₁ c₂ : List (ℕ × ℕ)} {v r : ℕ}
    (h : cacheLookup c₁ v = some r) : cacheLookup (c₁ ++ c₂) v = some r := by
  unfold cacheLookup at h ⊢
  rw [List.find?_append]
  cases hf : c₁.find? (fun p => decide (p.1 = v)) with
  | none => simp [hf] at h
  | some p => simp only [hf, Option.map_some] at h; simp [h]

theorem cacheLookup_some_mem {c : List (ℕ × ℕ)} {v r : ℕ}
    (h : cacheLookup c v = some r) : (v, r) ∈ c := by
  unfold cacheLookup at h
  cases hf : c.find? (fun p => decide (p.1 = v)) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hp := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    rcases p with ⟨a, b⟩
    simp only [decide_eq_true_eq] at hp
    subst hp h
    exact hmem

theorem cacheLookup_isSome_of_mem {c : List (ℕ × ℕ)} {v r : ℕ}
    (h : (v, r) ∈ c) : ∃ r', cacheLookup c v = some r' := by
  unfold cacheLookup
  cases hf : c.find? (fun p => decide (p.1 = v)) with
  | none =>
    exact absurd (by simp : decide ((v, r).1 = v) = true) (List.find?_eq_none.mp hf (v, r) h)
  | some p => exact ⟨p.2, rfl⟩

/-- Encoding for cache lists `List (ℕ × ℕ)`. -/
abbrev cacheEnc : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

theorem length_cacheEnc (c : List (ℕ × ℕ)) :
    (cacheEnc c).length =
      (c.map fun x => 2 * (encPair encNat encNat x).length + 1).sum := by
  rw [cacheEnc, length_encList]

theorem cacheEnc_append (c₁ c₂ : List (ℕ × ℕ)) :
    cacheEnc (c₁ ++ c₂) = cacheEnc c₁ ++ cacheEnc c₂ := by
  rw [cacheEnc, encList_append]

/-- Encoding for evaluator state `(x₀, cache, hist)`. -/
abbrev parEvalEnc : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) ↪ List Bool :=
  encPair encNat (encPair cacheEnc (encList (encList encBits)))

theorem computableInPolyTime_cacheLookup :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => cacheLookup p.1 p.2)
      (encPair cacheEnc encNat) (encOption encNat) := by
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? (fun q => decide (q.1 = p.2)))
      (encPair cacheEnc encNat) (encOption (encPair encNat encNat)) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst cacheEnc encNat) ?_
    have hp := ComputableInPolyTime.fst (encPair cacheEnc encNat) (encPair encNat encNat)
    have hq := ComputableInPolyTime.snd (encPair cacheEnc encNat) (encPair encNat encNat)
    exact ComputableInPolyTime.decide_eq' hq.fst' hp.snd'
  exact (ComputableInPolyTime.optionElimWithInput hfind (.const none)
    ((ComputableInPolyTime.optionSome encNat).comp
      ((ComputableInPolyTime.snd (encPair cacheEnc encNat)
        (encPair encNat encNat)).snd'))).of_enc_eq
    fun p => by
      simp only [cacheLookup]
      cases p.1.find? (fun q => decide (q.1 = p.2)) <;> rfl

/-- Auxiliary fold for summing oracle-round counts across a `Fin k`-tuple of children. -/
@[expose]
def roundsVecAux : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, rs => rs 0 + roundsVecAux (fun j => rs j.succ)

/-- Number of internal oracle rounds (`α` and `Read_c` nodes) inside a `PVParLang i`-term. -/
@[expose]
def parRounds {i : ℕ} : (PVParLang i).Term (Fin 1) → ℕ
  | .var _ => 0
  | .func (.pv _) ts => roundsVecAux (fun j => parRounds (ts j))
  | .func .alpha ts => parRounds (ts 0) + parRounds (ts 1) + 1
  | .func (.read _) ts => parRounds (ts 0) + parRounds (ts 1) + 1

/-- Auxiliary left-to-right evaluator across a `Fin k`-tuple of children. -/
@[expose]
def evalVecAux : ∀ {k : ℕ}, (Fin k → ℕ) →
    (Fin k → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ)) →
    ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → (Fin k → ℕ) × List (ℕ × ℕ)
  | 0, _, _, _, _, cache, _ => (Fin.elim0, cache)
  | _ + 1, rs, es, t₀, x₀, cache, hist =>
    let r0 := es 0 t₀ x₀ cache hist
    let rest := evalVecAux (fun j => rs j.succ) (fun j => es j.succ)
      (t₀ + rs 0) x₀ r0.2 hist
    (Fin.cons r0.1 rest.1, rest.2)

/-- Auxiliary left-to-right query dispatcher across a `Fin k`-tuple of children. -/
@[expose]
def queryVecAux : ∀ {k : ℕ}, (Fin k → ℕ) →
    (Fin k → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ)) →
    (Fin k → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → List (List Bool)) →
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → List (List Bool)
  | 0, _, _, _, _, _, _, _, _ => []
  | _ + 1, rs, es, qs, t₀, r, x₀, cache, hist =>
    if r < t₀ + rs 0 then qs 0 t₀ r x₀ cache hist
    else
      let r0 := es 0 t₀ x₀ cache hist
      queryVecAux (fun j => rs j.succ) (fun j => es j.succ) (fun j => qs j.succ)
        (t₀ + rs 0) r x₀ r0.2 hist

/-- Deterministic post-order evaluator of a `PVParLang i`-term using a Teacher reply history `hist`,
threading a first-occurrence-wins memoization cache. -/
@[expose]
def evalParTerm {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b) :
    (PVParLang i).Term (Fin 1) → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) →
      ℕ × List (ℕ × ℕ)
  | .var _, _, x₀, cache, _ => (x₀, cache)
  | .func (.pv f) ts, t₀, x₀, cache, hist =>
    let res := evalVecAux (fun j => parRounds (ts j))
      (fun j => evalParTerm b hb (ts j)) t₀ x₀ cache hist
    (f.fn res.1, res.2)
  | .func .alpha ts, t₀, x₀, cache, hist =>
    let rU := parRounds (ts 0)
    let rV := parRounds (ts 1)
    let uRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
    let vRes := evalParTerm b hb (ts 1) (t₀ + rU) x₀ uRes.2 hist
    let row := hist.getD (t₀ + rU + rV) []
    if uRes.1 = x₀ then
      let c3 := vRes.2 ++ [(vRes.1, bitsToCode0 (row.getD 0 []))]
      ((cacheLookup c3 vRes.1).getD 0, c3)
    else (0, vRes.2)
  | .func (.read c) ts, t₀, x₀, cache, hist =>
    let rL := parRounds (ts 0)
    let rA := parRounds (ts 1)
    let lRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
    let aRes := evalParTerm b hb (ts 1) (t₀ + rL) x₀ lRes.2 hist
    if pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1 then
      let entries := pvSeqDecode lRes.1
      let row := hist.getD (t₀ + rL + rA) []
      let defZ := row.getD 0 []
      let newPairs : List (ℕ × ℕ) :=
        (List.range entries.length).flatMap fun j =>
          let e := entries.getD j 0
          if pvFstFn e = x₀ then [(pvSndFn e, bitsToCode0 (row.getD j defZ))] else []
      let c3 := aRes.2 ++ newPairs
      let out := entries.map fun e =>
        if pvFstFn e = x₀ then (cacheLookup c3 (pvSndFn e)).getD 0 else 0
      (pvSeqEncode out, c3)
    else (0, aRes.2)

/-- Parallel query batch emitted by the Student at internal round `r` (`t₀ ≤ r < t₀ + parRounds s`)
when simulating a `PVParLang i`-term `s`. -/
@[expose]
def queryParTermAt {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b) :
    (PVParLang i).Term (Fin 1) → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) →
      List (List Bool)
  | .var _, _, _, _, _, _ => []
  | .func (.pv _) ts, t₀, r, x₀, cache, hist =>
    queryVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
      (fun j => queryParTermAt b hb (ts j)) t₀ r x₀ cache hist
  | .func .alpha ts, t₀, r, x₀, cache, hist =>
    let rU := parRounds (ts 0)
    let rV := parRounds (ts 1)
    if r < t₀ + rU then queryParTermAt b hb (ts 0) t₀ r x₀ cache hist
    else
      let uRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
      if r < t₀ + rU + rV then queryParTermAt b hb (ts 1) (t₀ + rU) r x₀ uRes.2 hist
      else
        let vRes := evalParTerm b hb (ts 1) (t₀ + rU) x₀ uRes.2 hist
        [if uRes.1 = x₀ then codeToBits0 vRes.1 else [] ]
  | .func (.read c) ts, t₀, r, x₀, cache, hist =>
    let rL := parRounds (ts 0)
    let rA := parRounds (ts 1)
    if r < t₀ + rL then queryParTermAt b hb (ts 0) t₀ r x₀ cache hist
    else
      let lRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
      if r < t₀ + rL + rA then queryParTermAt b hb (ts 1) (t₀ + rL) r x₀ lRes.2 hist
      else
        let aRes := evalParTerm b hb (ts 1) (t₀ + rL) x₀ lRes.2 hist
        if pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1 then
          (pvSeqDecode lRes.1).map fun e =>
            if pvFstFn e = x₀ then codeToBits0 (pvSndFn e) else []
        else []

/-- Round-`r` query function of the compiled Student for fixed `r : ℕ`. -/
@[expose]
def parStudentRound {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) (r : ℕ)
    (p : List Bool × List (List (List Bool))) : List (List Bool) :=
  if r < parRounds s then
    queryParTermAt b hb s 0 r (bitsToCode0 p.1) [] p.2
  else
    [codeToBits0 (evalParTerm b hb s 0 (bitsToCode0 p.1) [] p.2).1]

theorem roundsVecAux_zero (rs : Fin 0 → ℕ) : roundsVecAux rs = 0 := rfl

theorem roundsVecAux_succ {k : ℕ} (rs : Fin (k + 1) → ℕ) :
    roundsVecAux rs = rs 0 + roundsVecAux (fun j => rs j.succ) := rfl

theorem parRounds_var {i : ℕ} (a : Fin 1) : parRounds (i := i) (Term.var a) = 0 := rfl

theorem parRounds_pv {i m : ℕ} (f : PVFunc i m) (ts : Fin m → (PVParLang i).Term (Fin 1)) :
    parRounds (Term.func (.pv f) ts) = roundsVecAux (fun j => parRounds (ts j)) := rfl

theorem parRounds_alpha {i : ℕ} (ts : Fin 2 → (PVParLang i).Term (Fin 1)) :
    parRounds (Term.func .alpha ts) = parRounds (ts 0) + parRounds (ts 1) + 1 := rfl

theorem parRounds_read {i : ℕ} (c : ℕ) (ts : Fin 2 → (PVParLang i).Term (Fin 1)) :
    parRounds (Term.func (.read c) ts) = parRounds (ts 0) + parRounds (ts 1) + 1 := rfl

theorem evalVecAux_zero (rs : Fin 0 → ℕ)
    (es : Fin 0 → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ))
    (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    evalVecAux rs es t₀ x₀ cache hist = (Fin.elim0, cache) := rfl

theorem evalVecAux_succ {k : ℕ} (rs : Fin (k + 1) → ℕ)
    (es : Fin (k + 1) → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ))
    (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    evalVecAux rs es t₀ x₀ cache hist =
      (let r0 := es 0 t₀ x₀ cache hist
       let rest := evalVecAux (fun j => rs j.succ) (fun j => es j.succ)
         (t₀ + rs 0) x₀ r0.2 hist
       (Fin.cons r0.1 rest.1, rest.2)) := rfl

theorem queryVecAux_zero (rs : Fin 0 → ℕ) (es qs) (t₀ r x₀ cache hist) :
    queryVecAux rs es qs t₀ r x₀ cache hist = [] := rfl

theorem queryVecAux_succ {k : ℕ} (rs : Fin (k + 1) → ℕ) (es qs) (t₀ r x₀ cache hist) :
    queryVecAux rs es qs t₀ r x₀ cache hist =
      (if r < t₀ + rs 0 then qs 0 t₀ r x₀ cache hist
       else
         let r0 := es 0 t₀ x₀ cache hist
         queryVecAux (fun j => rs j.succ) (fun j => es j.succ) (fun j => qs j.succ)
           (t₀ + rs 0) r x₀ r0.2 hist) := rfl

theorem evalParTerm_var {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b) (a : Fin 1)
    (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    evalParTerm (i := i) b hb (Term.var a) t₀ x₀ cache hist = (x₀, cache) := rfl

theorem evalParTerm_pv {i m : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (f : PVFunc i m) (ts : Fin m → (PVParLang i).Term (Fin 1))
    (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    evalParTerm b hb (Term.func (.pv f) ts) t₀ x₀ cache hist =
      (let res := evalVecAux (fun j => parRounds (ts j))
         (fun j => evalParTerm b hb (ts j)) t₀ x₀ cache hist
       (f.fn res.1, res.2)) := rfl

theorem evalParTerm_alpha {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (ts : Fin 2 → (PVParLang i).Term (Fin 1))
    (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    evalParTerm b hb (Term.func .alpha ts) t₀ x₀ cache hist =
      (let rU := parRounds (ts 0)
       let rV := parRounds (ts 1)
       let uRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
       let vRes := evalParTerm b hb (ts 1) (t₀ + rU) x₀ uRes.2 hist
       let row := hist.getD (t₀ + rU + rV) []
       if uRes.1 = x₀ then
         let c3 := vRes.2 ++ [(vRes.1, bitsToCode0 (row.getD 0 []))]
         ((cacheLookup c3 vRes.1).getD 0, c3)
       else (0, vRes.2)) := rfl

theorem evalParTerm_read {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b) (c : ℕ)
    (ts : Fin 2 → (PVParLang i).Term (Fin 1))
    (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    evalParTerm b hb (Term.func (.read c) ts) t₀ x₀ cache hist =
      (let rL := parRounds (ts 0)
       let rA := parRounds (ts 1)
       let lRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
       let aRes := evalParTerm b hb (ts 1) (t₀ + rL) x₀ lRes.2 hist
       if pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1 then
         let entries := pvSeqDecode lRes.1
         let row := hist.getD (t₀ + rL + rA) []
         let defZ := row.getD 0 []
         let newPairs : List (ℕ × ℕ) :=
           (List.range entries.length).flatMap fun j =>
             let e := entries.getD j 0
             if pvFstFn e = x₀ then [(pvSndFn e, bitsToCode0 (row.getD j defZ))] else []
         let c3 := aRes.2 ++ newPairs
         let out := entries.map fun e =>
           if pvFstFn e = x₀ then (cacheLookup c3 (pvSndFn e)).getD 0 else 0
         (pvSeqEncode out, c3)
       else (0, aRes.2)) := rfl

theorem queryParTermAt_alpha {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (ts : Fin 2 → (PVParLang i).Term (Fin 1))
    (t₀ r x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    queryParTermAt b hb (Term.func .alpha ts) t₀ r x₀ cache hist =
      (let rU := parRounds (ts 0)
       let rV := parRounds (ts 1)
       if r < t₀ + rU then queryParTermAt b hb (ts 0) t₀ r x₀ cache hist
       else
         let uRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
         if r < t₀ + rU + rV then queryParTermAt b hb (ts 1) (t₀ + rU) r x₀ uRes.2 hist
         else
           let vRes := evalParTerm b hb (ts 1) (t₀ + rU) x₀ uRes.2 hist
           [if uRes.1 = x₀ then codeToBits0 vRes.1 else [] ]) := rfl

theorem queryParTermAt_read {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b) (c : ℕ)
    (ts : Fin 2 → (PVParLang i).Term (Fin 1))
    (t₀ r x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) :
    queryParTermAt b hb (Term.func (.read c) ts) t₀ r x₀ cache hist =
      (let rL := parRounds (ts 0)
       let rA := parRounds (ts 1)
       if r < t₀ + rL then queryParTermAt b hb (ts 0) t₀ r x₀ cache hist
       else
         let lRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
         if r < t₀ + rL + rA then queryParTermAt b hb (ts 1) (t₀ + rL) r x₀ lRes.2 hist
         else
           let aRes := evalParTerm b hb (ts 1) (t₀ + rL) x₀ lRes.2 hist
           if pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1 then
             (pvSeqDecode lRes.1).map fun e =>
               if pvFstFn e = x₀ then codeToBits0 (pvSndFn e) else []
           else []) := rfl

theorem parStudentRound_of_lt {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) {r : ℕ} (hr : r < parRounds s)
    (p : List Bool × List (List (List Bool))) :
    parStudentRound b hb s r p = queryParTermAt b hb s 0 r (bitsToCode0 p.1) [] p.2 := by
  simp only [parStudentRound, hr, ↓reduceIte]

theorem parStudentRound_of_not_lt {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) {r : ℕ} (hr : ¬ r < parRounds s)
    (p : List Bool × List (List (List Bool))) :
    parStudentRound b hb s r p =
      [codeToBits0 (evalParTerm b hb s 0 (bitsToCode0 p.1) [] p.2).1] := by
  simp only [parStudentRound, hr, ↓reduceIte]

/-- Finite-dispatch Student strategy over rounds `0, …, N - 1`. -/
@[expose]
def dispatchRounds (g : ℕ → List Bool × List (List (List Bool)) → List (List Bool)) :
    ℕ → List Bool × ℕ × List (List (List Bool)) → List (List Bool)
  | 0, _ => []
  | R + 1, (X, t, hist) =>
    if t = R then g R (X, hist) else dispatchRounds g R (X, t, hist)

theorem dispatchRounds_eq (g : ℕ → List Bool × List (List (List Bool)) → List (List Bool))
    {N t : ℕ} (ht : t < N) (X : List Bool) (hist : List (List (List Bool))) :
    dispatchRounds g N (X, t, hist) = g t (X, hist) := by
  induction N with
  | zero => omega
  | succ R ih =>
    unfold dispatchRounds
    by_cases h : t = R
    · subst h; simp
    · simp only [h, ↓reduceIte]
      exact ih (by omega)

/-- Compiled Student strategy `parStudent b hb s` for a `PVParLang i`-term `s`. -/
def parStudent {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    List Bool × ℕ × List (List (List Bool)) → List (List Bool) :=
  dispatchRounds (parStudentRound b hb s) (parRounds s + 1)

theorem parStudent_apply {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) {t : ℕ} (ht : t < parRounds s + 1)
    (X : List Bool) (hist : List (List (List Bool))) :
    parStudent b hb s (X, t, hist) = parStudentRound b hb s t (X, hist) :=
  dispatchRounds_eq (parStudentRound b hb s) ht X hist

/-! ### History-prefix congruence for `evalParTerm` and `queryParTermAt` -/

private theorem evalVecAux_hist_congr {k : ℕ} {rs : Fin k → ℕ}
    {es : Fin k → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ)}
    (hes : ∀ (j : Fin k) (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      (∀ t, t₀ ≤ t → t < t₀ + rs j → h₁.getD t [] = h₂.getD t []) →
      es j t₀ x₀ cache h₁ = es j t₀ x₀ cache h₂) :
    ∀ (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      (∀ t, t₀ ≤ t → t < t₀ + roundsVecAux rs → h₁.getD t [] = h₂.getD t []) →
      evalVecAux rs es t₀ x₀ cache h₁ = evalVecAux rs es t₀ x₀ cache h₂ := by
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro t₀ x₀ cache h₁ h₂ hcongr
    simp only [evalVecAux, roundsVecAux] at hcongr ⊢
    have h0 : es 0 t₀ x₀ cache h₁ = es 0 t₀ x₀ cache h₂ :=
      hes 0 t₀ x₀ cache h₁ h₂ (fun t h1 h2 => hcongr t h1 (by omega))
    rw [h0]
    have hrest := ih (rs := fun j => rs j.succ) (es := fun j => es j.succ)
      (fun j => hes j.succ) (t₀ + rs 0) x₀ (es 0 t₀ x₀ cache h₂).2 h₁ h₂
      (fun t h1 h2 => hcongr t (by omega) (by omega))
    rw [hrest]

private theorem queryVecAux_hist_congr {k : ℕ} {rs : Fin k → ℕ}
    {es : Fin k → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ)}
    {qs : Fin k → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → List (List Bool)}
    (hes : ∀ (j : Fin k) (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      (∀ t, t₀ ≤ t → t < t₀ + rs j → h₁.getD t [] = h₂.getD t []) →
      es j t₀ x₀ cache h₁ = es j t₀ x₀ cache h₂)
    (hqs : ∀ (j : Fin k) (t₀ r x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      t₀ ≤ r → r < t₀ + rs j →
      (∀ t, t₀ ≤ t → t < r → h₁.getD t [] = h₂.getD t []) →
      qs j t₀ r x₀ cache h₁ = qs j t₀ r x₀ cache h₂) :
    ∀ (t₀ r x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      t₀ ≤ r → r < t₀ + roundsVecAux rs →
      (∀ t, t₀ ≤ t → t < r → h₁.getD t [] = h₂.getD t []) →
      queryVecAux rs es qs t₀ r x₀ cache h₁ = queryVecAux rs es qs t₀ r x₀ cache h₂ := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ hr; simp [roundsVecAux] at hr; omega
  | succ k ih =>
    intro t₀ r x₀ cache h₁ h₂ hr1 hr2 hcongr
    simp only [queryVecAux, roundsVecAux] at hr2 ⊢
    by_cases hlt : r < t₀ + rs 0
    · simp only [hlt, ↓reduceIte]
      exact hqs 0 t₀ r x₀ cache h₁ h₂ hr1 hlt hcongr
    · simp only [hlt, ↓reduceIte]
      have h0 : es 0 t₀ x₀ cache h₁ = es 0 t₀ x₀ cache h₂ :=
        hes 0 t₀ x₀ cache h₁ h₂ (fun t h1 h2 => hcongr t h1 (by omega))
      rw [h0]
      exact ih (rs := fun j => rs j.succ) (es := fun j => es j.succ) (qs := fun j => qs j.succ)
        (fun j => hes j.succ) (fun j => hqs j.succ)
        (t₀ + rs 0) r x₀ (es 0 t₀ x₀ cache h₂).2 h₁ h₂
        (by omega) (by omega) (fun t h1 h2 => hcongr t (by omega) h2)

theorem evalParTerm_hist_congr {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    ∀ (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      (∀ t, t₀ ≤ t → t < t₀ + parRounds s → h₁.getD t [] = h₂.getD t []) →
      evalParTerm b hb s t₀ x₀ cache h₁ = evalParTerm b hb s t₀ x₀ cache h₂ := by
  induction s with
  | var _ => intro _ _ _ _ _ _; rfl
  | func f ts ih =>
    cases f with
    | pv g =>
      intro t₀ x₀ cache h₁ h₂ hcongr
      simp only [evalParTerm, parRounds] at hcongr ⊢
      rw [evalVecAux_hist_congr (fun j => ih j) t₀ x₀ cache h₁ h₂ hcongr]
    | alpha =>
      intro t₀ x₀ cache h₁ h₂ hcongr
      simp only [evalParTerm, parRounds] at hcongr ⊢
      have hu := ih 0 t₀ x₀ cache h₁ h₂ (fun t h1 h2 => hcongr t h1 (by omega))
      rw [hu]
      have hv := ih 1 (t₀ + parRounds (ts 0)) x₀
        (evalParTerm b hb (ts 0) t₀ x₀ cache h₂).2 h₁ h₂
        (fun t h1 h2 => hcongr t (by omega) (by omega))
      rw [hv, hcongr (t₀ + parRounds (ts 0) + parRounds (ts 1)) (by omega) (by omega)]
    | read c =>
      intro t₀ x₀ cache h₁ h₂ hcongr
      simp only [evalParTerm, parRounds] at hcongr ⊢
      have hl := ih 0 t₀ x₀ cache h₁ h₂ (fun t h1 h2 => hcongr t h1 (by omega))
      rw [hl]
      have ha := ih 1 (t₀ + parRounds (ts 0)) x₀
        (evalParTerm b hb (ts 0) t₀ x₀ cache h₂).2 h₁ h₂
        (fun t h1 h2 => hcongr t (by omega) (by omega))
      rw [ha, hcongr (t₀ + parRounds (ts 0) + parRounds (ts 1)) (by omega) (by omega)]

theorem queryParTermAt_hist_congr {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    ∀ (t₀ r x₀ : ℕ) (cache : List (ℕ × ℕ)) (h₁ h₂ : List (List (List Bool))),
      t₀ ≤ r → r < t₀ + parRounds s →
      (∀ t, t₀ ≤ t → t < r → h₁.getD t [] = h₂.getD t []) →
      queryParTermAt b hb s t₀ r x₀ cache h₁ = queryParTermAt b hb s t₀ r x₀ cache h₂ := by
  induction s with
  | var _ => intro _ _ _ _ _ _ _ hr; simp [parRounds] at hr; omega
  | func f ts ih =>
    cases f with
    | pv g =>
      intro t₀ r x₀ cache h₁ h₂ hr1 hr2 hcongr
      simp only [queryParTermAt, parRounds] at hr2 ⊢
      exact queryVecAux_hist_congr (fun j => evalParTerm_hist_congr b hb (ts j))
        (fun j => ih j) t₀ r x₀ cache h₁ h₂ hr1 hr2 hcongr
    | alpha =>
      intro t₀ r x₀ cache h₁ h₂ hr1 hr2 hcongr
      simp only [queryParTermAt, parRounds] at hr2 ⊢
      by_cases hlt1 : r < t₀ + parRounds (ts 0)
      · simp only [hlt1, ↓reduceIte]
        exact ih 0 t₀ r x₀ cache h₁ h₂ hr1 hlt1 hcongr
      · simp only [hlt1, ↓reduceIte]
        have hu := evalParTerm_hist_congr b hb (ts 0) t₀ x₀ cache h₁ h₂
          (fun t h1 h2 => hcongr t h1 (by omega))
        rw [hu]
        by_cases hlt2 : r < t₀ + parRounds (ts 0) + parRounds (ts 1)
        · simp only [hlt2, ↓reduceIte]
          exact ih 1 (t₀ + parRounds (ts 0)) r x₀
            (evalParTerm b hb (ts 0) t₀ x₀ cache h₂).2 h₁ h₂
            (by omega) hlt2 (fun t h1 h2 => hcongr t (by omega) h2)
        · simp only [hlt2, ↓reduceIte]
          have hv := evalParTerm_hist_congr b hb (ts 1) (t₀ + parRounds (ts 0)) x₀
            (evalParTerm b hb (ts 0) t₀ x₀ cache h₂).2 h₁ h₂
            (fun t h1 h2 => hcongr t (by omega) (by omega))
          rw [hv]
    | read c =>
      intro t₀ r x₀ cache h₁ h₂ hr1 hr2 hcongr
      simp only [queryParTermAt, parRounds] at hr2 ⊢
      by_cases hlt1 : r < t₀ + parRounds (ts 0)
      · simp only [hlt1, ↓reduceIte]
        exact ih 0 t₀ r x₀ cache h₁ h₂ hr1 hlt1 hcongr
      · simp only [hlt1, ↓reduceIte]
        have hl := evalParTerm_hist_congr b hb (ts 0) t₀ x₀ cache h₁ h₂
          (fun t h1 h2 => hcongr t h1 (by omega))
        rw [hl]
        by_cases hlt2 : r < t₀ + parRounds (ts 0) + parRounds (ts 1)
        · simp only [hlt2, ↓reduceIte]
          exact ih 1 (t₀ + parRounds (ts 0)) r x₀
            (evalParTerm b hb (ts 0) t₀ x₀ cache h₂).2 h₁ h₂
            (by omega) hlt2 (fun t h1 h2 => hcongr t (by omega) h2)
        · simp only [hlt2, ↓reduceIte]
          have ha := evalParTerm_hist_congr b hb (ts 1) (t₀ + parRounds (ts 0)) x₀
            (evalParTerm b hb (ts 0) t₀ x₀ cache h₂).2 h₁ h₂
            (fun t h1 h2 => hcongr t (by omega) (by omega))
          rw [ha]

/-! ### Oracle polynomial-time computability of the compiled Student -/

private theorem computableInPolyTime_parEvalArg :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × List (ℕ × ℕ)) =>
        (q.1.1, q.2.2, q.1.2.2))
      (encPair parEvalEnc (encPair encNat cacheEnc)) parEvalEnc := by
  have hq1 := ComputableInPolyTime.fst parEvalEnc (encPair encNat cacheEnc)
  have hq2 := ComputableInPolyTime.snd parEvalEnc (encPair encNat cacheEnc)
  exact hq1.fst'.prod (hq2.snd'.prod hq1.snd'.snd')

private theorem evalVecAux_computable {i k : ℕ} {rs : Fin k → ℕ}
    {es : Fin k → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ)}
    (hes : ∀ (j : Fin k) (t₀ : ℕ),
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) => es j t₀ p.1 p.2.1 p.2.2)
        parEvalEnc (encPair encNat cacheEnc)) :
    ∀ t₀ : ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
          evalVecAux rs es t₀ p.1 p.2.1 p.2.2)
        parEvalEnc (encPair (encFinVec encNat k) cacheEnc) := by
  induction k with
  | zero =>
    intro t₀
    have hplain : ComputableInPolyTime
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
          ((Fin.elim0 : Fin 0 → ℕ), p.2.1))
        parEvalEnc (encPair (encFinVec encNat 0) cacheEnc) :=
      (ComputableInPolyTime.const Fin.elim0).prod
        ((ComputableInPolyTime.snd encNat _).fst')
    exact hplain.computableInPolyTimeWithOracle _
  | succ k ih =>
    intro t₀
    have h0 := hes 0 t₀
    have hrest := ih (rs := fun j => rs j.succ) (es := fun j => es j.succ)
      (fun j => hes j.succ) (t₀ + rs 0)
    have hstep : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × List (ℕ × ℕ)) =>
          (q.2.1, evalVecAux (fun j => rs j.succ) (fun j => es j.succ) (t₀ + rs 0)
            q.1.1 q.2.2 q.1.2.2))
        (encPair parEvalEnc (encPair encNat cacheEnc))
        (encPair encNat (encPair (encFinVec encNat k) cacheEnc)) := by
      have hv0 : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × List (ℕ × ℕ)) => q.2.1)
          (encPair parEvalEnc (encPair encNat cacheEnc)) encNat :=
        ((ComputableInPolyTime.snd parEvalEnc
          (encPair encNat cacheEnc)).fst').computableInPolyTimeWithOracle _
      exact hv0.prod (hrest.preprocess computableInPolyTime_parEvalArg)
    have hcons : ComputableInPolyTime
        (fun q : ℕ × (Fin k → ℕ) × List (ℕ × ℕ) => (Fin.cons q.1 q.2.1, q.2.2))
        (encPair encNat (encPair (encFinVec encNat k) cacheEnc))
        (encPair (encFinVec encNat (k + 1)) cacheEnc) := by
      have ha := ComputableInPolyTime.fst encNat (encPair (encFinVec encNat k) cacheEnc)
      have hvec : ComputableInPolyTime
          (fun q : ℕ × (Fin k → ℕ) × List (ℕ × ℕ) => List.ofFn q.2.1)
          (encPair encNat (encPair (encFinVec encNat k) cacheEnc)) (encList encNat) :=
        ((ComputableInPolyTime.snd encNat (encPair (encFinVec encNat k) cacheEnc)).fst').of_enc_eq
          fun q => (encFinVec_apply encNat k q.2.1).symm
      have hfin : ComputableInPolyTime
          (fun q : ℕ × (Fin k → ℕ) × List (ℕ × ℕ) => (Fin.cons q.1 q.2.1 : Fin (k + 1) → ℕ))
          (encPair encNat (encPair (encFinVec encNat k) cacheEnc)) (encFinVec encNat (k + 1)) :=
        ((ComputableInPolyTime.cons encNat).comp (ha.prod hvec)).of_enc_eq fun q => by
          rw [encFinVec_apply, List.ofFn_succ]; rfl
      exact hfin.prod ((ComputableInPolyTime.snd encNat _).snd')
    exact (oracle_bind_with
      (g := fun p r => (r.1, evalVecAux (fun j => rs j.succ) (fun j => es j.succ) (t₀ + rs 0)
        p.1 r.2 p.2.2)) h0 hstep).map hcons

private theorem queryVecAux_computable {i k : ℕ} {rs : Fin k → ℕ}
    {es : Fin k → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → ℕ × List (ℕ × ℕ)}
    {qs : Fin k → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List (List Bool)) → List (List Bool)}
    (hes : ∀ (j : Fin k) (t₀ : ℕ),
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) => es j t₀ p.1 p.2.1 p.2.2)
        parEvalEnc (encPair encNat cacheEnc))
    (hqs : ∀ (j : Fin k) (t₀ r : ℕ),
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) => qs j t₀ r p.1 p.2.1 p.2.2)
        parEvalEnc (encList encBits)) :
    ∀ t₀ r : ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
          queryVecAux rs es qs t₀ r p.1 p.2.1 p.2.2)
        parEvalEnc (encList encBits) := by
  induction k with
  | zero =>
    intro _ _
    exact (ComputableInPolyTime.const ([] : List (List Bool))).computableInPolyTimeWithOracle _
  | succ k ih =>
    intro t₀ r
    simp only [queryVecAux]
    split_ifs with hlt
    · exact hqs 0 t₀ r
    · have hrest := ih (rs := fun j => rs j.succ) (es := fun j => es j.succ)
        (qs := fun j => qs j.succ) (fun j => hes j.succ) (fun j => hqs j.succ) (t₀ + rs 0) r
      exact oracle_bind_with
        (g := fun p res => queryVecAux (fun j => rs j.succ) (fun j => es j.succ)
          (fun j => qs j.succ) (t₀ + rs 0) r p.1 res.2 p.2.2)
        (hes 0 t₀) (hrest.preprocess computableInPolyTime_parEvalArg)

/-- Shared oracle helper: evaluate two consecutive child terms `(ts 0, ts 1)` threading cache. -/
private theorem evalPair_computable {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (t₀ : ℕ) (u v : (PVParLang i).Term (Fin 1))
    (hu : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
        evalParTerm b hb u t₀ p.1 p.2.1 p.2.2)
      parEvalEnc (encPair encNat cacheEnc))
    (hv : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
        evalParTerm b hb v (t₀ + parRounds u) p.1 p.2.1 p.2.2)
      parEvalEnc (encPair encNat cacheEnc)) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
        let r0 := evalParTerm b hb u t₀ p.1 p.2.1 p.2.2
        (r0.1, evalParTerm b hb v (t₀ + parRounds u) p.1 r0.2 p.2.2))
      parEvalEnc (encPair encNat (encPair encNat cacheEnc)) := by
  have hstep : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × List (ℕ × ℕ)) =>
        (q.2.1, evalParTerm b hb v (t₀ + parRounds u) q.1.1 q.2.2 q.1.2.2))
      (encPair parEvalEnc (encPair encNat cacheEnc))
      (encPair encNat (encPair encNat cacheEnc)) := by
    have hq1 := ComputableInPolyTime.fst parEvalEnc (encPair encNat cacheEnc)
    have hq2 := ComputableInPolyTime.snd parEvalEnc (encPair encNat cacheEnc)
    have harg : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × List (ℕ × ℕ)) =>
          (q.1.1, q.2.2, q.1.2.2))
        (encPair parEvalEnc (encPair encNat cacheEnc)) parEvalEnc :=
      hq1.fst'.prod (hq2.snd'.prod hq1.snd'.snd')
    exact (hq2.fst'.computableInPolyTimeWithOracle _).prod (hv.preprocess harg)
  exact oracle_bind_with
    (g := fun p r0 => (r0.1, evalParTerm b hb v (t₀ + parRounds u) p.1 r0.2 p.2.2)) hu hstep

theorem evalParTerm_computable {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    ∀ t₀ : ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
          evalParTerm b hb s t₀ p.1 p.2.1 p.2.2)
        parEvalEnc (encPair encNat cacheEnc) := by
  induction s with
  | var _ =>
    intro _
    exact ((ComputableInPolyTime.fst encNat _).prod
      ((ComputableInPolyTime.snd encNat _).fst')).computableInPolyTimeWithOracle _
  | func f ts ih =>
    cases f with
    | pv g =>
      intro t₀
      have hvec := evalVecAux_computable (rs := fun j => parRounds (ts j)) (fun j => ih j) t₀
      have hpost : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun q : (Fin _ → ℕ) × List (ℕ × ℕ) => (g.fn q.1, q.2))
          (encPair (encFinVec encNat _) cacheEnc) (encPair encNat cacheEnc) :=
        (g.computable.preprocess (ComputableInPolyTime.fst _ cacheEnc)).prod
          ((ComputableInPolyTime.snd _ cacheEnc).computableInPolyTimeWithOracle _)
      exact oracle_comp hpost hvec
    | alpha =>
      intro t₀
      have hboth := evalPair_computable b hb t₀ (ts 0) (ts 1) (ih 0 t₀)
        (ih 1 (t₀ + parRounds (ts 0)))
      let encQ := encPair parEvalEnc (encPair encNat (encPair encNat cacheEnc))
      let post : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) →
          ℕ × List (ℕ × ℕ) := fun q =>
        let row := q.1.2.2.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
        if q.2.1 = q.1.1 then
          let c3 := q.2.2.2 ++ [(q.2.2.1, bitsToCode0 (row.getD 0 []))]
          ((cacheLookup c3 q.2.2.1).getD 0, c3)
        else (0, q.2.2.2)
      have hpost : ComputableInPolyTime post encQ (encPair encNat cacheEnc) := by
        have hq1 := ComputableInPolyTime.fst parEvalEnc (encPair encNat (encPair encNat cacheEnc))
        have hq2 := ComputableInPolyTime.snd parEvalEnc (encPair encNat (encPair encNat cacheEnc))
        have hx₀ := hq1.fst'
        have hhist := hq1.snd'.snd'
        have huVal := hq2.fst'
        have hvVal := hq2.snd'.fst'
        have hc2 := hq2.snd'.snd'
        have hrow := ComputableInPolyTime.listGetDWithInput hhist
          (.const (t₀ + parRounds (ts 0) + parRounds (ts 1))) []
        have hz := ComputableInPolyTime.listGetDWithInput hrow (.const 0) []
        have hpair := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
          ((hvVal.prod (computableInPolyTime_bitsToCode0.comp hz)).prod (.const []))
        have hc3 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hc2.prod hpair)
        have hlook := ComputableInPolyTime.optionGetDWithInput
          (computableInPolyTime_cacheLookup.comp (hc3.prod hvVal)) (.const 0)
        have hcond := ComputableInPolyTime.decide_eq' huVal hx₀
        have hite := ComputableInPolyTime.ite' hcond (hlook.prod hc3)
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod hc2)
        convert hite using 1
        funext q; simp only [post, Function.comp_apply, decide_eq_true_eq]
      exact oracle_bind_with (g := fun p q => post (p, q)) hboth
        (hpost.computableInPolyTimeWithOracle _)
    | read c =>
      intro t₀
      have hboth := evalPair_computable b hb t₀ (ts 0) (ts 1) (ih 0 t₀)
        (ih 1 (t₀ + parRounds (ts 0)))
      let encQ := encPair parEvalEnc (encPair encNat (encPair encNat cacheEnc))
      let post : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) →
          ℕ × List (ℕ × ℕ) := fun q =>
        if pvSeqIsFn q.2.1 = 1 ∧ pvSeqLenFn q.2.1 ≤ pvBoundPowFn b c q.2.2.1 then
          let entries := pvSeqDecode q.2.1
          let row := q.1.2.2.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
          let defZ := row.getD 0 []
          let newPairs : List (ℕ × ℕ) :=
            (List.range entries.length).flatMap fun j =>
              let e := entries.getD j 0
              if pvFstFn e = q.1.1 then [(pvSndFn e, bitsToCode0 (row.getD j defZ))] else []
          let c3 := q.2.2.2 ++ newPairs
          let out := entries.map fun e =>
            if pvFstFn e = q.1.1 then (cacheLookup c3 (pvSndFn e)).getD 0 else 0
          (pvSeqEncode out, c3)
        else (0, q.2.2.2)
      have hpost : ComputableInPolyTime post encQ (encPair encNat cacheEnc) := by
        have hq1 := ComputableInPolyTime.fst parEvalEnc (encPair encNat (encPair encNat cacheEnc))
        have hq2 := ComputableInPolyTime.snd parEvalEnc (encPair encNat (encPair encNat cacheEnc))
        have hx₀ := hq1.fst'
        have hhist := hq1.snd'.snd'
        have hlVal := hq2.fst'
        have haVal := hq2.snd'.fst'
        have hc2 := hq2.snd'.snd'
        have hentries := computableInPolyTime_pvSeqDecode.comp hlVal
        have hrow := ComputableInPolyTime.listGetDWithInput hhist
          (.const (t₀ + parRounds (ts 0) + parRounds (ts 1))) []
        have hdefZ := ComputableInPolyTime.listGetDWithInput hrow (.const 0) []
        have hrange := ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp hentries)
        have hnewPairs : ComputableInPolyTime
            (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) =>
              (List.range (pvSeqDecode q.2.1).length).flatMap fun j =>
                let e := (pvSeqDecode q.2.1).getD j 0
                let row := q.1.2.2.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
                if pvFstFn e = q.1.1 then
                  [(pvSndFn e, bitsToCode0 (row.getD j (row.getD 0 [])))]
                else [])
            encQ cacheEnc := by
          refine ComputableInPolyTime.flatMapWithInput hrange ?_
          have hp1 := ComputableInPolyTime.fst encQ encUnary
          have hj := ComputableInPolyTime.snd encQ encUnary
          have he := ComputableInPolyTime.listGetDWithInput (hentries.comp hp1) hj 0
          have hfst := computableInPolyTime_pvFstFn.comp he
          have hsnd := computableInPolyTime_pvSndFn.comp he
          have hzj := ComputableInPolyTime.optionGetDWithInput
            (ComputableInPolyTime.getElem? (hrow.comp hp1) hj) (hdefZ.comp hp1)
          have hzj' : ComputableInPolyTime
              (fun p : ((ℕ × List (ℕ × ℕ) × List (List (List Bool))) ×
                  (ℕ × ℕ × List (ℕ × ℕ))) × ℕ =>
                let row := p.1.1.2.2.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
                row.getD p.2 (row.getD 0 []))
              (encPair encQ encUnary) encBits := by
            convert hzj using 1
            funext p; simp [List.getD_eq_getElem?_getD]
          have hitem := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
            ((hsnd.prod (computableInPolyTime_bitsToCode0.comp hzj')).prod (.const []))
          have hcondJ := ComputableInPolyTime.decide_eq' hfst (hx₀.comp hp1)
          have hite := ComputableInPolyTime.ite' hcondJ hitem (.const [])
          convert hite using 1
          funext p; simp only [Function.comp_apply, decide_eq_true_eq]
        have hc3 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
          (hc2.prod hnewPairs)
        have houtList : ComputableInPolyTime
            (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) =>
              (pvSeqDecode q.2.1).map fun e =>
                if pvFstFn e = q.1.1 then
                  (cacheLookup (q.2.2.2 ++ (List.range (pvSeqDecode q.2.1).length).flatMap fun j =>
                    let e' := (pvSeqDecode q.2.1).getD j 0
                    let row := q.1.2.2.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
                    if pvFstFn e' = q.1.1 then
                      [(pvSndFn e', bitsToCode0 (row.getD j (row.getD 0 [])))]
                    else []) (pvSndFn e)).getD 0
                else 0)
            encQ (encList encNat) := by
          refine ComputableInPolyTime.mapWithInput hentries ?_
          have hp1 := ComputableInPolyTime.fst encQ encNat
          have he := ComputableInPolyTime.snd encQ encNat
          have hfst := computableInPolyTime_pvFstFn.comp he
          have hsnd := computableInPolyTime_pvSndFn.comp he
          have hlook := ComputableInPolyTime.optionGetDWithInput
            (computableInPolyTime_cacheLookup.comp ((hc3.comp hp1).prod hsnd)) (.const 0)
          have hcondE := ComputableInPolyTime.decide_eq' hfst (hx₀.comp hp1)
          have hite := ComputableInPolyTime.ite' hcondE hlook (.const 0)
          convert hite using 1
          funext p; simp only [Function.comp_apply, decide_eq_true_eq]
        have hcond1 := ComputableInPolyTime.decide_eq'
          (computableInPolyTime_pvSeqIsFn.comp hlVal) (.const 1)
        have hcond2 := ComputableInPolyTime.binary_le.comp
          ((computableInPolyTime_pvSeqLenFn.comp hlVal).prod
            ((computableInPolyTime_pvBoundPowFn hb c).comp haVal))
        have hite := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hcond1 hcond2)
          ((computableInPolyTime_pvSeqEncode.comp houtList).prod hc3)
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod hc2)
        convert hite using 1
        funext q
        simp only [post, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      exact oracle_bind_with (g := fun p q => post (p, q)) hboth
        (hpost.computableInPolyTimeWithOracle _)

theorem queryParTermAt_computable {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    ∀ t₀ r : ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : ℕ × List (ℕ × ℕ) × List (List (List Bool)) =>
          queryParTermAt b hb s t₀ r p.1 p.2.1 p.2.2)
        parEvalEnc (encList encBits) := by
  induction s with
  | var _ =>
    intro _ _
    exact (ComputableInPolyTime.const ([] : List (List Bool))).computableInPolyTimeWithOracle _
  | func f ts ih =>
    cases f with
    | pv g =>
      intro t₀ r
      exact queryVecAux_computable (rs := fun j => parRounds (ts j))
        (fun j => evalParTerm_computable b hb (ts j)) (fun j => ih j) t₀ r
    | alpha =>
      intro t₀ r
      simp only [queryParTermAt]
      split_ifs with h1 h2
      · exact ih 0 t₀ r
      · exact oracle_bind_with
          (g := fun p res => queryParTermAt b hb (ts 1) (t₀ + parRounds (ts 0)) r p.1 res.2 p.2.2)
          (evalParTerm_computable b hb (ts 0) t₀)
          ((ih 1 (t₀ + parRounds (ts 0)) r).preprocess computableInPolyTime_parEvalArg)
      · have hboth := evalPair_computable b hb t₀ (ts 0) (ts 1)
          (evalParTerm_computable b hb (ts 0) t₀)
          (evalParTerm_computable b hb (ts 1) (t₀ + parRounds (ts 0)))
        let encQ := encPair parEvalEnc (encPair encNat (encPair encNat cacheEnc))
        have hpost : ComputableInPolyTime
            (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) =>
              [if q.2.1 = q.1.1 then codeToBits0 q.2.2.1 else [] ])
            encQ (encList encBits) := by
          have hq1 := ComputableInPolyTime.fst parEvalEnc (encPair encNat (encPair encNat cacheEnc))
          have hq2 := ComputableInPolyTime.snd parEvalEnc (encPair encNat (encPair encNat cacheEnc))
          have hcond := ComputableInPolyTime.decide_eq' hq2.fst' hq1.fst'
          have hitem := ComputableInPolyTime.ite' hcond
            (computableInPolyTime_codeToBits0.comp hq2.snd'.fst') (.const [])
          have hres := (ComputableInPolyTime.cons encBits).comp (hitem.prod (.const []))
          convert hres using 1
          funext q; simp only [Function.comp_apply, decide_eq_true_eq]
        exact oracle_bind_with
          (g := fun p q => [if q.1 = p.1 then codeToBits0 q.2.1 else [] ]) hboth
          (hpost.computableInPolyTimeWithOracle _)
    | read c =>
      intro t₀ r
      simp only [queryParTermAt]
      split_ifs with h1 h2
      · exact ih 0 t₀ r
      · exact oracle_bind_with
          (g := fun p res => queryParTermAt b hb (ts 1) (t₀ + parRounds (ts 0)) r p.1 res.2 p.2.2)
          (evalParTerm_computable b hb (ts 0) t₀)
          ((ih 1 (t₀ + parRounds (ts 0)) r).preprocess computableInPolyTime_parEvalArg)
      · have hboth := evalPair_computable b hb t₀ (ts 0) (ts 1)
          (evalParTerm_computable b hb (ts 0) t₀)
          (evalParTerm_computable b hb (ts 1) (t₀ + parRounds (ts 0)))
        let encQ := encPair parEvalEnc (encPair encNat (encPair encNat cacheEnc))
        have hpost : ComputableInPolyTime
            (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) =>
              if pvSeqIsFn q.2.1 = 1 ∧ pvSeqLenFn q.2.1 ≤ pvBoundPowFn b c q.2.2.1 then
                (pvSeqDecode q.2.1).map fun e =>
                  if pvFstFn e = q.1.1 then codeToBits0 (pvSndFn e) else []
              else [])
            encQ (encList encBits) := by
          have hq1 := ComputableInPolyTime.fst parEvalEnc (encPair encNat (encPair encNat cacheEnc))
          have hq2 := ComputableInPolyTime.snd parEvalEnc (encPair encNat (encPair encNat cacheEnc))
          have hx₀ := hq1.fst'
          have hlVal := hq2.fst'
          have haVal := hq2.snd'.fst'
          have hentries := computableInPolyTime_pvSeqDecode.comp hlVal
          have hmap : ComputableInPolyTime
              (fun q : (ℕ × List (ℕ × ℕ) × List (List (List Bool))) × (ℕ × ℕ × List (ℕ × ℕ)) =>
                (pvSeqDecode q.2.1).map fun e =>
                  if pvFstFn e = q.1.1 then codeToBits0 (pvSndFn e) else [])
              encQ (encList encBits) := by
            refine ComputableInPolyTime.mapWithInput hentries ?_
            have hp1 := ComputableInPolyTime.fst encQ encNat
            have he := ComputableInPolyTime.snd encQ encNat
            have hcondE := ComputableInPolyTime.decide_eq'
              (computableInPolyTime_pvFstFn.comp he) (hx₀.comp hp1)
            have hite := ComputableInPolyTime.ite' hcondE
              (computableInPolyTime_codeToBits0.comp (computableInPolyTime_pvSndFn.comp he))
              (.const [])
            convert hite using 1
            funext p; simp only [Function.comp_apply, decide_eq_true_eq]
          have hcond1 := ComputableInPolyTime.decide_eq'
            (computableInPolyTime_pvSeqIsFn.comp hlVal) (.const 1)
          have hcond2 := ComputableInPolyTime.binary_le.comp
            ((computableInPolyTime_pvSeqLenFn.comp hlVal).prod
              ((computableInPolyTime_pvBoundPowFn hb c).comp haVal))
          have hite := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hcond1 hcond2)
            hmap (.const [])
          convert hite using 1
          funext q; simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        exact oracle_bind_with
          (g := fun p q =>
            if pvSeqIsFn q.1 = 1 ∧ pvSeqLenFn q.1 ≤ pvBoundPowFn b c q.2.1 then
              (pvSeqDecode q.1).map fun e =>
                if pvFstFn e = p.1 then codeToBits0 (pvSndFn e) else []
            else []) hboth (hpost.computableInPolyTimeWithOracle _)

theorem parStudentRound_computable {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) (r : ℕ) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (parStudentRound b hb s r)
      (encPair encBits (encList (encList encBits))) (encList encBits) := by
  have hprep : ComputableInPolyTime
      (fun p : List Bool × List (List (List Bool)) => (bitsToCode0 p.1, ([] : List (ℕ × ℕ)), p.2))
      (encPair encBits (encList (encList encBits))) parEvalEnc :=
    (computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.fst _ _)).prod
      ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.snd _ _))
  unfold parStudentRound
  split_ifs with hlt
  · exact (queryParTermAt_computable b hb s 0 r).preprocess hprep
  · have hev := (evalParTerm_computable b hb s 0).preprocess hprep
    have hpost : ComputableInPolyTime (fun q : ℕ × List (ℕ × ℕ) => [codeToBits0 q.1])
        (encPair encNat cacheEnc) (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.fst encNat cacheEnc)).prod
          (.const []))
    exact hev.map hpost

theorem parStudent_computable {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (parStudent b hb s) studentInputEnc (encList encBits) := by
  unfold parStudent
  suffices ∀ N : ℕ, ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (dispatchRounds (parStudentRound b hb s) N) studentInputEnc (encList encBits) from
    this (parRounds s + 1)
  intro N
  induction N with
  | zero =>
    exact (ComputableInPolyTime.const ([] : List (List Bool))).computableInPolyTimeWithOracle _
  | succ R ih =>
    have hcond : ComputableInPolyTime
        (fun p : List Bool × ℕ × List (List (List Bool)) => decide (p.2.1 = R))
        studentInputEnc encBool :=
      ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encBits _).fst') (.const R)
    have harg : ComputableInPolyTime
        (fun p : List Bool × ℕ × List (List (List Bool)) => (p.1, p.2.2))
        studentInputEnc (encPair encBits (encList (encList encBits))) :=
      (ComputableInPolyTime.fst encBits _).prod ((ComputableInPolyTime.snd encBits _).snd')
    exact oracle_ite (hcond.computableInPolyTimeWithOracle _)
      ((parStudentRound_computable b hb s R).preprocess harg) ih

end Papers.arxiv_2602_19934
