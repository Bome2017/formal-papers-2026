module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35631.Benchmarks
public import Papers.arxiv_2609_35631.LowerBound
public import Papers.arxiv_2609_35631.RRSEGMain

/-!
# RRSEG Schedule Shape, Fixed-Query Instantiation, Anytime Doubling, and Benchmark Non-Vacuity

Formalization under standard Lean axioms of the schedule diagnostics, constructive fixed-query
oracle instantiation, anytime doubling wrapper, and joint benchmark instantiation for Recentered
Regularized Stochastic Extragradient (RRSEG) from *Accelerated Algorithms for Stochastic Monotone
Inclusions with Fixed Queries* (`arXiv:2609.35631`):
1. Shape of the concrete regularization schedule (Appendix D.8): monotonicity, upper bound $a_k \le
   L$, exact unclipped increment identity $a_{k+1} - a_k = \frac{a_k^2}{9 L + (9 Q_N - 1) a_k}$,
   and strict monotonicity of the increment map on $(0, \infty)$.
2. Constructive `FixedQueryMethod` instantiation of RRSEG with `queriesPerIter := 2` (`rrsegReplay`,
   `rrsegQueryAt`, `rrsegExactOracleAlgo`, `rrsegFixedQueryMethod`), proving query-for-query
   agreement with `rrsegOutput` on interleaved streams `rrsegInterleave ξ ζ`.
3. Anytime doubling wrapper (Appendix F.1): `rrsegDoublingHorizon`, `rrsegDoublingTotalIters`,
   horizon lower bound $N_s > T / 4$, anytime $O(L^2 D^2 / T^2 + \sigma^2 \log^3 T / T)$ rate, and
   fixed-query count $2 T$.
4. Joint non-vacuity instantiation of RRSEG on the two-dimensional composite benchmark (Problem 3)
   over the infinite product probability space of four-Rademacher seeds.

## Source correspondence

Anchored to `appendices/rrseg_fbf_proof.tex` (Appendix D.8,
lines 848–880) and `appendices/discussion_full.tex` (Appendix F.1,
lines 1–34):
- `\label{app:rrseg-schedule}`: `rrsegExplicitA_mono`, `rrsegExplicitA_le_L`,
  `rrsegExplicitA_increment_eq`, `strictMonoOn_rrsegIncrement`, `rrsegExplicitA_increment_mono`.
- Fixed-query 2-queries/iter realization (Section 6, line 82 & Appendix F.1, lines 32–33):
  `rrsegReplay`, `rrsegQueryAt`, `rrsegExactOracleAlgo`, `runOracleOutput_rrsegExactOracleAlgo`,
  `rrsegFixedQueryMethod`, `runOracleOutput_rrsegFixedQueryMethod`.
- `\label{app:rrseg-anytime}`: `rrsegDoublingHorizon`, `rrsegDoublingTotalIters`,
  `rrsegDoubling_horizon_gt_quarter`, `rrsegDoubling_asymptotic_rate`,
  `rrsegDoubling_queries_per_iter`.
- Joint benchmark instantiation (Appendix E.4, Problem 3): `problem3_isRRSEGSampleSeq`,
  `problem3_rrseg_explicit_convergence`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. Appendix D.8: Shape of the Concrete Regularization Schedule -/

section ScheduleShape

/-- For the explicit schedule ($L > 0$, $N \ge 19$), the regularization sequence $a_k$ is
monotone nondecreasing. -/
theorem rrsegExplicitA_mono {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 19 ≤ N) :
    Monotone (rrsegPowerA L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N)) := by
  have ha₀ := rrsegExplicitA0_bounds hL hN
  have hQ := rrsegExplicitQ_gt_one hN
  exact monotone_rrsegPowerA ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith)

/-- For the explicit schedule ($L > 0$, $N \ge 19$), the regularization parameter remains bounded
above by $L$: $a_k \le L$ for all $k$. -/
theorem rrsegExplicitA_le_L {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 19 ≤ N) (k : ℕ) :
    rrsegPowerA L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N) k ≤ L := by
  have ha₀ := rrsegExplicitA0_bounds hL hN
  have hQ := rrsegExplicitQ_gt_one hN
  exact rrsegPowerA_le ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith) k

/-- Exact unclipped increment identity (Appendix D.8): for the explicit schedule ($L > 0$,
$N \ge 19$), whenever $a_{k+1} < L$,
$$a_{k+1} - a_k = \frac{\frac{1}{3} \eta_k a_k^2}{1 - \frac{1}{3} \eta_k a_k} =
  \frac{a_k^2}{9 L + (9 Q_N - 1) a_k}.$$ -/
theorem rrsegExplicitA_increment_eq {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 19 ≤ N) {k : ℕ}
    (hlt : rrsegPowerA L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N) (k + 1) < L) :
    let Q := rrsegExplicitQ N
    let a₀ := rrsegExplicitA0 L N
    let a := rrsegPowerA L Q (1 / 3) a₀ k
    let η := rrsegPowerEta L Q (1 / 3) a₀ k
    rrsegPowerA L Q (1 / 3) a₀ (k + 1) - a =
        ((1 / 3 : ℝ) * η * a ^ 2) / (1 - (1 / 3 : ℝ) * η * a) ∧
      ((1 / 3 : ℝ) * η * a ^ 2) / (1 - (1 / 3 : ℝ) * η * a) =
        a ^ 2 / (9 * L + (9 * Q - 1) * a) := by
  intro Q a₀ a η
  have ha₀ := rrsegExplicitA0_bounds hL hN
  have hQ : 1 < Q := rrsegExplicitQ_gt_one hN
  have ha_pos : 0 < a :=
    rrsegPowerA_pos ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith) k
  have h1sub : 0 < 1 - (1 / 3 : ℝ) * η * a :=
    one_sub_gamma_mul_eta_mul_a_pos ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith) k
  have hunclip : rrsegPowerA L Q (1 / 3) a₀ (k + 1) = a / (1 - (1 / 3 : ℝ) * η * a) := by
    rw [rrsegPowerA_succ] at hlt ⊢
    rcases min_cases L (a / (1 - (1 / 3 : ℝ) * η * a)) with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · exact min_eq_right h2.le
  have hden1 : 0 < L + Q * a := by nlinarith
  have hden2 : 0 < 9 * L + (9 * Q - 1) * a := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hunclip, div_sub' h1sub.ne', div_eq_div_iff h1sub.ne' h1sub.ne']; ring
  · have hη_eq : η = 1 / (3 * (L + Q * a)) := rrsegPowerEta_apply L Q (1 / 3) a₀ k
    rw [hη_eq]; field_simp [hden1.ne', hden2.ne']; ring

/-- For $L > 0$ and $Q > 1$, the increment map $a \mapsto \frac{a^2}{9 L + (9 Q - 1) a}$ is
strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_rrsegIncrement {L Q : ℝ} (hL : 0 < L) (hQ : 1 < Q) :
    StrictMonoOn (fun a : ℝ ↦ a ^ 2 / (9 * L + (9 * Q - 1) * a)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := ha
  have hb_pos : 0 < b := hb
  have hda : 0 < 9 * L + (9 * Q - 1) * a := by nlinarith
  have hdb : 0 < 9 * L + (9 * Q - 1) * b := by nlinarith
  rw [div_lt_div_iff₀ hda hdb]
  have hdiff : b ^ 2 * (9 * L + (9 * Q - 1) * a) - a ^ 2 * (9 * L + (9 * Q - 1) * b) =
      (b - a) * (9 * L * (b + a) + (9 * Q - 1) * a * b) := by ring
  have hterm : 0 < 9 * L * (b + a) + (9 * Q - 1) * a * b := by
    have h1 : 0 < 9 * L * (b + a) := by nlinarith
    have h2 : 0 < (9 * Q - 1) * a * b := mul_pos (mul_pos (by linarith) ha_pos) hb_pos
    linarith
  have hpos : 0 < (b - a) * (9 * L * (b + a) + (9 * Q - 1) * a * b) :=
    mul_pos (sub_pos.mpr hab) hterm
  linarith

/-- Monotonicity of unclipped regularization increments (Appendix D.8): for the explicit schedule
($L > 0$, $N \ge 19$), whenever $k \le j$ and $a_{j+1} < L$, the increment satisfies
$a_{k+1} - a_k \le a_{j+1} - a_j$. -/
theorem rrsegExplicitA_increment_mono {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 19 ≤ N) {k j : ℕ}
    (hkj : k ≤ j)
    (hj : rrsegPowerA L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N) (j + 1) < L) :
    let Q := rrsegExplicitQ N
    let a₀ := rrsegExplicitA0 L N
    rrsegPowerA L Q (1 / 3) a₀ (k + 1) - rrsegPowerA L Q (1 / 3) a₀ k ≤
      rrsegPowerA L Q (1 / 3) a₀ (j + 1) - rrsegPowerA L Q (1 / 3) a₀ j := by
  intro Q a₀
  have hmono := rrsegExplicitA_mono hL hN
  have ha₀ := rrsegExplicitA0_bounds hL hN
  have hQ : 1 < Q := rrsegExplicitQ_gt_one hN
  have hk_lt : rrsegPowerA L Q (1 / 3) a₀ (k + 1) < L :=
    lt_of_le_of_lt (hmono (Nat.add_le_add_right hkj 1)) hj
  have heq_k := rrsegExplicitA_increment_eq hL hN hk_lt
  have heq_j := rrsegExplicitA_increment_eq hL hN hj
  rw [heq_k.1, heq_k.2, heq_j.1, heq_j.2]
  have hak : 0 < rrsegPowerA L Q (1 / 3) a₀ k :=
    rrsegPowerA_pos ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith) k
  have haj : 0 < rrsegPowerA L Q (1 / 3) a₀ j :=
    rrsegPowerA_pos ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith) j
  exact (strictMonoOn_rrsegIncrement hL hQ).monotoneOn hak haj (hmono hkj)

end ScheduleShape

/-! ### 2. Constructive Fixed-Query Method Instantiation for RRSEG -/

section FixedQueryInstantiation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Replay the RRSEG state $(z_k, c_k)$ purely from the initial point `z₀`, resolvent access to
`A`, schedule `(a₀, η, lam)`, and the first `2 * k` stochastic oracle evaluations. -/
noncomputable def rrsegReplay (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) :
    (k : ℕ) → (Fin (2 * k) → H) → H × H
  | 0, _ => (z₀, z₀)
  | k + 1, obs =>
    let obsPrev : Fin (2 * k) → H := fun i ↦ obs ⟨i.1, by omega⟩
    let st := rrsegReplay A z₀ a₀ η lam k obsPrev
    let ak := rrsegA a₀ lam k
    let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2)
    let yk := MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)
    let zk1 := yk - η k • (obs ⟨2 * k + 1, by omega⟩ + ak • (yk - st.2) - f1)
    let ck1 := (rrsegA a₀ lam (k + 1))⁻¹ • (ak • st.2 + lam k • zk1)
    (zk1, ck1)

/-- Base case of `rrsegReplay`. -/
@[simp, grind =]
theorem rrsegReplay_zero (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (obs : Fin 0 → H) : rrsegReplay A z₀ a₀ η lam 0 obs = (z₀, z₀) := by
  unfold rrsegReplay; rfl

/-- Step recurrence of `rrsegReplay`. -/
theorem rrsegReplay_succ (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (k : ℕ)
    (obs : Fin (2 * (k + 1)) → H) :
    rrsegReplay A z₀ a₀ η lam (k + 1) obs =
      let obsPrev : Fin (2 * k) → H := fun i ↦ obs ⟨i.1, by omega⟩
      let st := rrsegReplay A z₀ a₀ η lam k obsPrev
      let ak := rrsegA a₀ lam k
      let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2)
      let yk := MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)
      let zk1 := yk - η k • (obs ⟨2 * k + 1, by omega⟩ + ak • (yk - st.2) - f1)
      let ck1 := (rrsegA a₀ lam (k + 1))⁻¹ • (ak • st.2 + lam k • zk1)
      (zk1, ck1) := by
  conv_lhs => unfold rrsegReplay

/-- Query index and query point issued by RRSEG at oracle step `t < Q`. Even steps `2 * k` query
sample `2 * k` at $z_k$, and odd steps `2 * k + 1` query sample `2 * k + 1` at $y_k$. -/
noncomputable def rrsegQueryAt (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (Q : ℕ)
    (t : Fin Q) (obs : Fin t.1 → H) : ℕ × H :=
  let k := t.1 / 2
  let obsK : Fin (2 * k) → H := fun i ↦ obs ⟨i.1, by omega⟩
  let st := rrsegReplay A z₀ a₀ η lam k obsK
  if ht : t.1 % 2 = 0 then (2 * k, st.1)
  else
    let ak := rrsegA a₀ lam k
    let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2)
    (2 * k + 1, MonotoneOperator.resolvent A (η k) (st.1 - η k • f1))

/-- Definitional unfolding of `rrsegQueryAt`. -/
theorem rrsegQueryAt_def (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (Q : ℕ)
    (t : Fin Q) (obs : Fin t.1 → H) :
    rrsegQueryAt A z₀ a₀ η lam Q t obs =
      let k := t.1 / 2
      let obsK : Fin (2 * k) → H := fun i ↦ obs ⟨i.1, by omega⟩
      let st := rrsegReplay A z₀ a₀ η lam k obsK
      if ht : t.1 % 2 = 0 then (2 * k, st.1)
      else
        let ak := rrsegA a₀ lam k
        let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2)
        (2 * k + 1, MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)) := by
  unfold rrsegQueryAt; rfl

private lemma rrsegReplay_eq_of_eq {A : H → Set H} {z₀ : H} {a₀ : ℝ} {η lam : ℕ → ℝ}
    {m k t : ℕ} (hm : m = k) (hm2 : 2 * m ≤ t) (hk2 : 2 * k ≤ t) (obs : Fin t → H) :
    rrsegReplay A z₀ a₀ η lam m (fun i ↦ obs ⟨i.1, lt_of_lt_of_le i.2 hm2⟩) =
      rrsegReplay A z₀ a₀ η lam k (fun i ↦ obs ⟨i.1, lt_of_lt_of_le i.2 hk2⟩) := by
  subst hm; rfl

private lemma rrsegQueryAt_even (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) {Q k : ℕ}
    (ht : 2 * k < Q) (obs : Fin (2 * k) → H) :
    rrsegQueryAt A z₀ a₀ η lam Q ⟨2 * k, ht⟩ obs =
      (2 * k, (rrsegReplay A z₀ a₀ η lam k obs).1) := by
  rw [rrsegQueryAt_def]
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  have hrep := rrsegReplay_eq_of_eq (A := A) (z₀ := z₀) (a₀ := a₀) (η := η) (lam := lam)
    hdiv (by omega) le_rfl obs
  dsimp only
  rw [dite_eq_left hmod]
  refine Prod.ext (by omega) ?_
  exact congrArg Prod.fst hrep

private lemma rrsegQueryAt_odd (A : H → Set H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) {Q k : ℕ}
    (ht : 2 * k + 1 < Q) (obs : Fin (2 * k + 1) → H) :
    rrsegQueryAt A z₀ a₀ η lam Q ⟨2 * k + 1, ht⟩ obs =
      let st := rrsegReplay A z₀ a₀ η lam k (fun i ↦ obs ⟨i.1, by omega⟩)
      let f1 := obs ⟨2 * k, by omega⟩ + rrsegA a₀ lam k • (st.1 - st.2)
      (2 * k + 1, MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)) := by
  rw [rrsegQueryAt_def]
  have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hrep := rrsegReplay_eq_of_eq (A := A) (z₀ := z₀) (a₀ := a₀) (η := η) (lam := lam)
    hdiv (by omega) (by omega) obs
  dsimp only
  rw [dite_eq_right hmod]
  refine Prod.ext (by omega) ?_
  have hobs : obs ⟨2 * ((2 * k + 1) / 2), by omega⟩ = obs ⟨2 * k, by omega⟩ := by
    congr 1; apply Fin.ext; dsimp only; omega
  change MonotoneOperator.resolvent A (η ((2 * k + 1) / 2))
      ((rrsegReplay A z₀ a₀ η lam ((2 * k + 1) / 2) _).1 -
        η ((2 * k + 1) / 2) • (obs ⟨2 * ((2 * k + 1) / 2), by omega⟩ +
          rrsegA a₀ lam ((2 * k + 1) / 2) •
            ((rrsegReplay A z₀ a₀ η lam ((2 * k + 1) / 2) _).1 -
              (rrsegReplay A z₀ a₀ η lam ((2 * k + 1) / 2) _).2))) = _
  rw [hrep, hobs, hdiv]

/-- Exact `(2 * N)`-query black-box `AdaptiveOracleAlgo` implementing `N` iterations of RRSEG and
computing the final composite output $\widehat{z}_N$ using the already-queried evaluations
$F_{\xi_k}(z_k)$ with zero extra oracle queries. -/
noncomputable def rrsegExactOracleAlgo (A : H → Set H) (z₀ : H) (L a₀ : ℝ) (η lam : ℕ → ℝ)
    (N m : ℕ) : AdaptiveOracleAlgo H (2 * N) PUnit.{1} where
  query t _ obs := rrsegQueryAt A z₀ a₀ η lam (2 * N) t obs
  output _ obs :=
    let zN := (rrsegReplay A z₀ a₀ η lam N obs).1
    let avg := ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N,
      if hk : 2 * k < 2 * N then obs ⟨2 * k, hk⟩ else 0
    MonotoneOperator.resolvent A (1 / L) (zN - (1 / L) • avg)

/-- Definitional unfolding of `rrsegExactOracleAlgo`. -/
theorem rrsegExactOracleAlgo_def (A : H → Set H) (z₀ : H) (L a₀ : ℝ) (η lam : ℕ → ℝ)
    (N m : ℕ) :
    rrsegExactOracleAlgo A z₀ L a₀ η lam N m =
      { query := fun t _ obs ↦ rrsegQueryAt A z₀ a₀ η lam (2 * N) t obs,
        output := fun _ obs ↦
          let zN := (rrsegReplay A z₀ a₀ η lam N obs).1
          let avg := ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N,
            if hk : 2 * k < 2 * N then obs ⟨2 * k, hk⟩ else 0
          MonotoneOperator.resolvent A (1 / L) (zN - (1 / L) • avg) } := by
  unfold rrsegExactOracleAlgo; rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma runOracleTranscript_cast_local {Ξ R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) :
    ∀ {s t : ℕ} (hst : s ≤ t) (ht : t ≤ Q) (i : Fin s),
      runOracleTranscript alg Fξ r ξ t ht ⟨i.1, lt_of_lt_of_le i.2 hst⟩ =
        runOracleTranscript alg Fξ r ξ s (hst.trans ht) i
  | _, 0, hst, _, i => False.elim (Nat.not_lt_zero i.1 (lt_of_lt_of_le i.2 hst))
  | s, t + 1, hst, ht, i => by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · have hst' : s ≤ t := Nat.le_of_lt_succ hlt
      rw [runOracleTranscript_succ, show (⟨i.1, lt_of_lt_of_le i.2 hst⟩ : Fin (t + 1)) =
          (⟨i.1, lt_of_lt_of_le i.2 hst'⟩ : Fin t).castSucc from rfl, Fin.snoc_castSucc]
      exact runOracleTranscript_cast_local alg Fξ r ξ hst' (Nat.le_of_succ_le ht) i

private lemma rrsegReplay_runOracleTranscript {Ξ : Type*} (A : H → Set H) (Fξ : Ξ → H → H)
    (z₀ : H) (L a₀ : ℝ) (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (N m : ℕ) :
    let ξinter : ℕ → Ξ := fun n ↦ if n % 2 = 0 then ξ (n / 2) else ζ (n / 2)
    ∀ (k : ℕ) (hk : k ≤ N),
      rrsegReplay A z₀ a₀ η lam k
          (fun i ↦ runOracleTranscript (rrsegExactOracleAlgo A z₀ L a₀ η lam N m)
            Fξ PUnit.unit ξinter (2 * k) (by omega) ⟨i.1, i.2⟩) =
        rrsegState A Fξ z₀ a₀ η lam ξ ζ k := by
  intro ξinter k hk
  let alg := rrsegExactOracleAlgo A z₀ L a₀ η lam N m
  have hquery : ∀ (t : Fin (2 * N)) (obs : Fin t.1 → H),
      alg.query t PUnit.unit obs = rrsegQueryAt A z₀ a₀ η lam (2 * N) t obs := fun _ _ ↦ by
    dsimp only [alg]; rw [rrsegExactOracleAlgo_def]
  induction k with
  | zero => rw [rrsegReplay_zero]; rfl
  | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      let obs : Fin (2 * (k + 1)) → H :=
        fun i ↦ runOracleTranscript alg Fξ PUnit.unit ξinter (2 * (k + 1)) (by omega) ⟨i.1, i.2⟩
      have hprev : (fun i : Fin (2 * k) ↦ obs ⟨i.1, by omega⟩) = fun i : Fin (2 * k) ↦
          runOracleTranscript alg Fξ PUnit.unit ξinter (2 * k) (by omega) ⟨i.1, i.2⟩ := by
        ext i; exact runOracleTranscript_cast_local alg Fξ PUnit.unit ξinter (by omega) (by omega) i
      have hst : rrsegReplay A z₀ a₀ η lam k (fun i ↦ obs ⟨i.1, by omega⟩) =
          rrsegState A Fξ z₀ a₀ η lam ξ ζ k := by rw [hprev]; exact ih'
      have hξ_even : ξinter (2 * k) = ξ k := by dsimp only [ξinter]; simp
      have hξ_odd : ξinter (2 * k + 1) = ζ k := by
        dsimp only [ξinter]
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [hdiv]
      have hq0 : obs ⟨2 * k, by omega⟩ =
          Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k) := by
        have hcast := runOracleTranscript_cast_local alg Fξ PUnit.unit ξinter (s := 2 * k + 1)
          (t := 2 * (k + 1)) (by omega) (by omega) ⟨2 * k, by omega⟩
        dsimp only [obs]; rw [hcast]
        change runOracleTranscript alg Fξ PUnit.unit ξinter ((2 * k) + 1) (by omega)
          (Fin.last _) = _
        rw [runOracleTranscript_succ, Fin.snoc_last, hquery, rrsegQueryAt_even]
        dsimp only; rw [hξ_even, ih', rrsegZ_def]
      have hq1 : obs ⟨2 * k + 1, by omega⟩ =
          Fξ (ζ k) (rrsegY A Fξ z₀ a₀ η lam ξ ζ k) := by
        dsimp only [obs]
        change runOracleTranscript alg Fξ PUnit.unit ξinter ((2 * k + 1) + 1) (by omega)
          (Fin.last _) = _
        rw [runOracleTranscript_succ, Fin.snoc_last, hquery, rrsegQueryAt_odd]
        have hprev2 : (fun i : Fin (2 * k) ↦
            runOracleTranscript alg Fξ PUnit.unit ξinter (2 * k + 1) (by omega) ⟨i.1, by omega⟩) =
            fun i ↦ runOracleTranscript alg Fξ PUnit.unit ξinter (2 * k) (by omega) ⟨i.1, i.2⟩ := by
          ext i; exact runOracleTranscript_cast_local alg Fξ PUnit.unit ξinter
            (by omega) (by omega) i
        have hlast0 : runOracleTranscript alg Fξ PUnit.unit ξinter (2 * k + 1) (by omega)
            ⟨2 * k, by omega⟩ = Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k) := by
          have hc := runOracleTranscript_cast_local alg Fξ PUnit.unit ξinter (s := 2 * k + 1)
            (t := 2 * (k + 1)) (by omega) (by omega) ⟨2 * k, by omega⟩
          rw [← hc]; exact hq0
        dsimp only; rw [hξ_odd, hprev2, ih', hlast0]
        rfl
      rw [rrsegReplay_succ]
      change (let st := rrsegReplay A z₀ a₀ η lam k (fun i ↦ obs ⟨i.1, by omega⟩);
        let ak := rrsegA a₀ lam k;
        let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2);
        let yk := MonotoneOperator.resolvent A (η k) (st.1 - η k • f1);
        let zk1 := yk - η k • (obs ⟨2 * k + 1, by omega⟩ + ak • (yk - st.2) - f1);
        let ck1 := (rrsegA a₀ lam (k + 1))⁻¹ • (ak • st.2 + lam k • zk1);
        (zk1, ck1)) = _
      rw [hst, hq0, hq1]; rfl

/-- Exact query-for-query agreement between `rrsegExactOracleAlgo` (`2 * N` oracle queries) and
`rrsegOutput` on any Hilbert space `H` and stochastic oracle `Fξ` with interleaved samples. -/
theorem runOracleOutput_rrsegExactOracleAlgo {Ξ : Type*} (A : H → Set H) (Fξ : Ξ → H → H)
    (z₀ : H) (L a₀ : ℝ) (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (N m : ℕ) :
    runOracleOutput (rrsegExactOracleAlgo A z₀ L a₀ η lam N m) Fξ PUnit.unit
        (fun n ↦ if n % 2 = 0 then ξ (n / 2) else ζ (n / 2)) =
      rrsegOutput Fξ A z₀ a₀ η lam ξ ζ L N m := by
  let ξinter : ℕ → Ξ := fun n ↦ if n % 2 = 0 then ξ (n / 2) else ζ (n / 2)
  let alg := rrsegExactOracleAlgo A z₀ L a₀ η lam N m
  have hrep := rrsegReplay_runOracleTranscript A Fξ z₀ L a₀ η lam ξ ζ N m
  rw [runOracleOutput_def]
  change (let obs := runOracleTranscript alg Fξ PUnit.unit ξinter (2 * N) le_rfl;
    let zN := (rrsegReplay A z₀ a₀ η lam N obs).1;
    let avg := ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico (N - m) N,
      if hk : 2 * k < 2 * N then obs ⟨2 * k, hk⟩ else 0;
    MonotoneOperator.resolvent A (1 / L) (zN - (1 / L) • avg)) = _
  rw [rrsegOutput_apply, rrsegAvgOracle_apply]
  have hzN : (rrsegReplay A z₀ a₀ η lam N
      (runOracleTranscript alg Fξ PUnit.unit ξinter (2 * N) le_rfl)).1 =
      rrsegZ A Fξ z₀ a₀ η lam ξ ζ N := by
    rw [rrsegZ_def]; exact congrArg Prod.fst (hrep N le_rfl)
  have hsum : (∑ k ∈ Finset.Ico (N - m) N,
      if hk : 2 * k < 2 * N then
        runOracleTranscript alg Fξ PUnit.unit ξinter (2 * N) le_rfl ⟨2 * k, hk⟩
      else 0) =
      ∑ k ∈ Finset.Ico (N - m) N, Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    have h2k : 2 * k < 2 * N := by omega
    rw [dite_eq_left h2k]
    have hcast := runOracleTranscript_cast_local alg Fξ PUnit.unit ξinter (s := 2 * k + 1)
      (t := 2 * N) (by omega) le_rfl ⟨2 * k, by omega⟩
    rw [hcast]
    change runOracleTranscript alg Fξ PUnit.unit ξinter ((2 * k) + 1) (by omega) (Fin.last _) = _
    rw [runOracleTranscript_succ, Fin.snoc_last]
    have hq : alg.query ⟨2 * k, by omega⟩ PUnit.unit
        (runOracleTranscript alg Fξ PUnit.unit ξinter (2 * k) (by omega)) =
        rrsegQueryAt A z₀ a₀ η lam (2 * N) ⟨2 * k, by omega⟩
          (runOracleTranscript alg Fξ PUnit.unit ξinter (2 * k) (by omega)) := by
      dsimp only [alg]; rw [rrsegExactOracleAlgo_def]
    rw [hq, rrsegQueryAt_even]
    dsimp only
    have hξ_even : ξinter (2 * k) = ξ k := by dsimp only [ξinter]; simp
    rw [hξ_even, hrep k (Nat.le_of_lt hkN), rrsegZ_def]
  dsimp only
  rw [hzN, hsum]

omit [InnerProductSpace ℝ H] in
private lemma continuous_pi_restrict_local {m n : ℕ} (hmn : m ≤ n) :
    Continuous fun (obs : Fin n → H) (i : Fin m) ↦ obs ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ :=
  continuous_pi fun i ↦ @continuous_apply (Fin n) (fun _ ↦ H) _ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

variable [CompleteSpace H]

private lemma continuous_rrsegReplay {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (z₀ : H) (a₀ : ℝ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (lam : ℕ → ℝ) :
    ∀ k : ℕ, Continuous (rrsegReplay A z₀ a₀ η lam k)
  | 0 => continuous_const
  | k + 1 => by
      have ih := continuous_rrsegReplay hA z₀ a₀ hη lam k
      have hprev := ih.comp
        (continuous_pi_restrict_local (H := H) (by omega : 2 * k ≤ 2 * (k + 1)))
      have hres := (hA.isFirmlyNonexpansive_resolvent (hη k)).lipschitzWith_one.continuous
      have hobs0 : Continuous fun obs : Fin (2 * (k + 1)) → H ↦ obs ⟨2 * k, by omega⟩ :=
        @continuous_apply (Fin (2 * (k + 1))) (fun _ ↦ H) _ ⟨2 * k, by omega⟩
      have hobs1 : Continuous fun obs : Fin (2 * (k + 1)) → H ↦ obs ⟨2 * k + 1, by omega⟩ :=
        @continuous_apply (Fin (2 * (k + 1))) (fun _ ↦ H) _ ⟨2 * k + 1, by omega⟩
      have hf1 := hobs0.add ((hprev.fst.sub hprev.snd).const_smul (rrsegA a₀ lam k))
      have hyk := hres.comp (hprev.fst.sub (hf1.const_smul (η k)))
      have hzk1 := hyk.sub
        (((hobs1.add ((hyk.sub hprev.snd).const_smul (rrsegA a₀ lam k))).sub hf1).const_smul (η k))
      have hck1 := ((hprev.snd.const_smul (rrsegA a₀ lam k)).add
        (hzk1.const_smul (lam k))).const_smul (rrsegA a₀ lam (k + 1))⁻¹
      have heq : rrsegReplay A z₀ a₀ η lam (k + 1) = fun obs ↦
          let st := rrsegReplay A z₀ a₀ η lam k (fun i ↦ obs ⟨i.1, by omega⟩)
          let ak := rrsegA a₀ lam k
          let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2)
          let yk := MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)
          let zk1 := yk - η k • (obs ⟨2 * k + 1, by omega⟩ + ak • (yk - st.2) - f1)
          let ck1 := (rrsegA a₀ lam (k + 1))⁻¹ • (ak • st.2 + lam k • zk1)
          (zk1, ck1) := funext fun obs ↦ rrsegReplay_succ A z₀ a₀ η lam k obs
      rw [heq]
      exact hzk1.prodMk hck1

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma continuous_finset_sum_local {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → H} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_rrsegQueryAt [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (z₀ : H) (a₀ : ℝ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (lam : ℕ → ℝ) (Q : ℕ) (t : Fin Q) :
    Measurable fun obs : Fin t.1 → H ↦ rrsegQueryAt A z₀ a₀ η lam Q t obs := by
  have hfun : (fun obs : Fin t.1 → H ↦ rrsegQueryAt A z₀ a₀ η lam Q t obs) =
      fun obs ↦
        let k := t.1 / 2
        let obsK : Fin (2 * k) → H := fun i ↦ obs ⟨i.1, by omega⟩
        let st := rrsegReplay A z₀ a₀ η lam k obsK
        if ht : t.1 % 2 = 0 then (2 * k, st.1)
        else
          let ak := rrsegA a₀ lam k
          let f1 := obs ⟨2 * k, by omega⟩ + ak • (st.1 - st.2)
          (2 * k + 1, MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)) :=
    funext fun obs ↦ rrsegQueryAt_def A z₀ a₀ η lam Q t obs
  rw [hfun]
  set k := t.1 / 2
  have hprev := (continuous_rrsegReplay hA z₀ a₀ hη lam k).comp
    (continuous_pi_restrict_local (H := H) (by omega : 2 * k ≤ t.1))
  by_cases heven : t.1 % 2 = 0
  · simp_rw [dite_eq_left heven]
    exact measurable_const.prodMk hprev.fst.measurable
  · simp_rw [dite_eq_right heven]
    have hobs0 : Continuous fun obs : Fin t.1 → H ↦ obs ⟨2 * k, by omega⟩ :=
      @continuous_apply (Fin t.1) (fun _ ↦ H) _ ⟨2 * k, by omega⟩
    have hf1 := hobs0.add ((hprev.fst.sub hprev.snd).const_smul (rrsegA a₀ lam k))
    have hres := (hA.isFirmlyNonexpansive_resolvent (hη k)).lipschitzWith_one.continuous
    exact measurable_const.prodMk (hres.comp (hprev.fst.sub (hf1.const_smul (η k)))).measurable

end FixedQueryInstantiation

/-- Constructive instantiation of `FixedQueryMethod` by RRSEG with `queriesPerIter := 2`
(exact `2 * N` queries per horizon $N$, implementing the Corollary 6.2 schedule for $N \ge 19$). -/
@[expose] noncomputable def rrsegFixedQueryMethod (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : FixedQueryMethod H where
  queriesPerIter := 2
  R := PUnit.{1}
  μR := Measure.dirac PUnit.unit
  stepAlgo A z₀ L _D _σ _LΔ N :=
    if 19 ≤ N then
      let a₀ := rrsegExplicitA0 L N
      let Q := rrsegExplicitQ N
      rrsegExactOracleAlgo A z₀ L a₀ (rrsegPowerEta L Q (1 / 3) a₀)
        (rrsegPowerLam L Q (1 / 3) a₀) N (rrsegExplicitM N)
    else
      { query := fun _ _ _ ↦ (0, z₀), output := fun _ _ ↦ z₀ }
  measurable_stepAlgo A hA z₀ L _D _σ _LΔ hL _hD _hσ _hLΔ N := by
    split_ifs with hN
    · set a₀ := rrsegExplicitA0 L N
      set Q := rrsegExplicitQ N
      have ha₀ := rrsegExplicitA0_bounds hL hN
      have hQ := rrsegExplicitQ_gt_one hN
      have hη : ∀ k, 0 < rrsegPowerEta L Q (1 / 3) a₀ k :=
        fun k ↦ rrsegPowerEta_pos ha₀.1 ha₀.2.le (by linarith) (by norm_num) (by linarith) k
      rw [rrsegExactOracleAlgo_def]
      refine ⟨fun t ↦ (measurable_rrsegQueryAt hA z₀ a₀ hη
          (rrsegPowerLam L Q (1 / 3) a₀) (2 * N) t).comp measurable_snd, ?_⟩
      have hzN := (continuous_rrsegReplay hA z₀ a₀ hη (rrsegPowerLam L Q (1 / 3) a₀) N).fst
      have hsum : Continuous fun obs : Fin (2 * N) → H ↦
          ∑ k ∈ Finset.Ico (N - rrsegExplicitM N) N,
            if hk : 2 * k < 2 * N then obs ⟨2 * k, hk⟩ else 0 :=
        continuous_finset_sum_local _ fun k _ ↦ by
          split_ifs with hk
          · exact @continuous_apply (Fin (2 * N)) (fun _ ↦ H) _ ⟨2 * k, hk⟩
          · exact continuous_const
      have hres := (hA.isFirmlyNonexpansive_resolvent (one_div_pos.mpr hL)).lipschitzWith_one
        |>.continuous
      have hout := hres.comp (hzN.sub ((hsum.const_smul (rrsegExplicitM N : ℝ)⁻¹).const_smul
        (1 / L)))
      exact hout.measurable.comp measurable_snd
    · exact ⟨fun _ ↦ measurable_const, measurable_const⟩

/-- For every $N \ge 19$, running `rrsegFixedQueryMethod` against stochastic oracle `Fξ` on the
interleaved sample stream `rrsegInterleave ξ ζ` reproduces `rrsegOutput` for the Corollary 6.2
schedule. -/
theorem runOracleOutput_rrsegFixedQueryMethod {Ω Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H → Set H) (Fξ : Ξ → H → H)
    (z₀ : H) (L D σ LΔ : ℝ) (ξ ζ : ℕ → Ω → Ξ) (ω : Ω) {N : ℕ} (hN : 19 ≤ N) :
    runOracleOutput ((rrsegFixedQueryMethod H).stepAlgo A z₀ L D σ LΔ N) Fξ PUnit.unit
        (fun n ↦ rrsegInterleave ξ ζ n ω) =
      let a₀ := rrsegExplicitA0 L N
      let Q := rrsegExplicitQ N
      rrsegOutput Fξ A z₀ a₀ (rrsegPowerEta L Q (1 / 3) a₀) (rrsegPowerLam L Q (1 / 3) a₀)
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L N (rrsegExplicitM N) := by
  have hstep : (rrsegFixedQueryMethod H).stepAlgo A z₀ L D σ LΔ N =
      rrsegExactOracleAlgo A z₀ L (rrsegExplicitA0 L N)
        (rrsegPowerEta L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N))
        (rrsegPowerLam L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N)) N
        (rrsegExplicitM N) := by
    change (if 19 ≤ N then _ else _) = _
    exact ite_eq_left_iff.mpr fun h ↦ absurd hN h
  have hinter : (fun n ↦ rrsegInterleave ξ ζ n ω) =
      fun n ↦ if n % 2 = 0 then ξ (n / 2) ω else ζ (n / 2) ω := by
    funext n; rw [rrsegInterleave_def]
  rw [hstep, hinter]
  exact runOracleOutput_rrsegExactOracleAlgo A Fξ z₀ L (rrsegExplicitA0 L N)
    (rrsegPowerEta L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N))
    (rrsegPowerLam L (rrsegExplicitQ N) (1 / 3) (rrsegExplicitA0 L N))
    (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) N (rrsegExplicitM N)

/-! ### 3. Appendix F.1: Anytime Doubling Wrapper for RRSEG -/

section AnytimeDoubling

/-- Stage-$s$ horizon $N_s := 2^s N_0$ of the doubling wrapper (`app:rrseg-anytime`). -/
def rrsegDoublingHorizon (N₀ s : ℕ) : ℕ := 2 ^ s * N₀

/-- Definitional unfolding of `rrsegDoublingHorizon`. -/
theorem rrsegDoublingHorizon_def (N₀ s : ℕ) : rrsegDoublingHorizon N₀ s = 2 ^ s * N₀ := by
  unfold rrsegDoublingHorizon; rfl

/-- Pointwise evaluation formula for `rrsegDoublingHorizon`. -/
@[simp, grind =]
theorem rrsegDoublingHorizon_apply (N₀ s : ℕ) : rrsegDoublingHorizon N₀ s = 2 ^ s * N₀ :=
  rrsegDoublingHorizon_def N₀ s

/-- Cumulative iterations $\sum_{j=0}^s N_j$ completed through stage $s$ of the doubling wrapper.
-/
def rrsegDoublingTotalIters (N₀ s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (s + 1), rrsegDoublingHorizon N₀ j

/-- Definitional unfolding of `rrsegDoublingTotalIters`. -/
theorem rrsegDoublingTotalIters_def (N₀ s : ℕ) :
    rrsegDoublingTotalIters N₀ s = ∑ j ∈ Finset.range (s + 1), rrsegDoublingHorizon N₀ j := by
  unfold rrsegDoublingTotalIters; rfl

/-- Pointwise evaluation formula for `rrsegDoublingTotalIters`. -/
@[simp, grind =]
theorem rrsegDoublingTotalIters_apply (N₀ s : ℕ) :
    rrsegDoublingTotalIters N₀ s = ∑ j ∈ Finset.range (s + 1), rrsegDoublingHorizon N₀ j :=
  rrsegDoublingTotalIters_def N₀ s

/-- Closed form $\sum_{j=0}^s 2^j N_0 = (2^{s+1} - 1) N_0$. -/
theorem rrsegDoublingTotalIters_eq (N₀ s : ℕ) :
    rrsegDoublingTotalIters N₀ s = (2 ^ (s + 1) - 1) * N₀ := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [rrsegDoublingTotalIters_apply, Finset.sum_range_succ, ← rrsegDoublingTotalIters_apply,
        ih, rrsegDoublingHorizon_apply]
      have hge : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by norm_num)
      have hge2 : 1 ≤ 2 ^ (s + 1 + 1) := Nat.one_le_pow (s + 1 + 1) 2 (by norm_num)
      zify [hge, hge2]
      have hpow : (2 : ℤ) ^ (s + 1 + 1) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
      rw [hpow]; ring

/-- **Horizon lower bound (Appendix F.1)**: if $\sum_{j=0}^s N_j \le T < \sum_{j=0}^{s+1} N_j$,
then $T / 4 < N_s$. -/
theorem rrsegDoubling_horizon_gt_quarter {N₀ s T : ℕ}
    (_hlo : rrsegDoublingTotalIters N₀ s ≤ T) (hhi : T < rrsegDoublingTotalIters N₀ (s + 1)) :
    (T : ℝ) / 4 < (rrsegDoublingHorizon N₀ s : ℝ) := by
  rw [rrsegDoublingTotalIters_eq] at hhi
  have hN₀ : 1 ≤ N₀ := by
    by_contra h0
    have hN0 : N₀ = 0 := by omega
    rw [hN0, mul_zero] at hhi; exact Nat.not_lt_zero T hhi
  have hlt_nat : T < 4 * rrsegDoublingHorizon N₀ s := by
    rw [rrsegDoublingHorizon_apply, ← mul_assoc]
    have hsub : 2 ^ (s + 1 + 1) - 1 < 4 * 2 ^ s := by
      have hpow : 2 ^ (s + 1 + 1) = 4 * 2 ^ s := by ring
      have hpos : 0 < 4 * 2 ^ s := by positivity
      omega
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right N₀ hsub.le)
  have hlt_real : (T : ℝ) < 4 * (rrsegDoublingHorizon N₀ s : ℝ) := by exact_mod_cast hlt_nat
  linarith

/-- **Anytime doubling rate (Appendix F.1)**: with explicit universal constant $C = 560000$, for
any base horizon $N_0 \ge 19$, stage $s \ge 0$, and total iteration budget $T$ satisfying
$\sum_{j=0}^s N_j \le T < \sum_{j=0}^{s+1} N_j$, the terminal output $\widehat{z}_{N_s}$ of the
completed run with horizon $N_s = 2^s N_0$ satisfies
$$\mathbb{E}[\mathcal{R}(\widehat{z}_{N_s})^2] \le
  560000 \left(\frac{L^2 D^2}{T^2} + \frac{\sigma^2 (\log T)^3}{T}\right).$$ -/
theorem rrsegDoubling_asymptotic_rate {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRRSEGSampleSeq P Pξ ξ ζ)
    {N₀ s T : ℕ} (hN₀ : 19 ≤ N₀)
    (hlo : rrsegDoublingTotalIters N₀ s ≤ T) (hhi : T < rrsegDoublingTotalIters N₀ (s + 1)) :
    let Ns := rrsegDoublingHorizon N₀ s
    let a₀ := rrsegExplicitA0 L Ns
    let Q := rrsegExplicitQ Ns
    let m := rrsegExplicitM Ns
    ∫ ω, residual F A
        (rrsegOutput Fξ A z₀ a₀ (rrsegPowerEta L Q (1 / 3) a₀)
          (rrsegPowerLam L Q (1 / 3) a₀) (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) L Ns m) ^ 2 ∂P ≤
      560000 * (L ^ 2 * D ^ 2 / (T : ℝ) ^ 2 +
        σ ^ 2 * Real.log (T : ℝ) ^ 3 / (T : ℝ)) := by
  intro Ns a₀ Q m
  have hNs_ge : 19 ≤ Ns := by
    dsimp only [Ns]; rw [rrsegDoublingHorizon_apply]
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
    exact le_trans hN₀ (Nat.le_mul_of_pos_left N₀ hpow)
  have hNs_le_T : Ns ≤ T := by
    have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
    have hle : rrsegDoublingHorizon N₀ s ≤ rrsegDoublingTotalIters N₀ s := by
      rw [rrsegDoublingTotalIters_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    exact le_trans hle hlo
  have hq : (T : ℝ) / 4 < (Ns : ℝ) := rrsegDoubling_horizon_gt_quarter hlo hhi
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := by exact_mod_cast (by omega : 0 < Ns)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hrate := rrseg_explicit_asymptotic_rate hprob hor hsamp hNs_ge
  have hinv_T : 1 / (Ns : ℝ) ≤ 4 / (T : ℝ) := by
    rw [div_le_div_iff₀ hNs_pos hT_pos]; linarith
  have hinv_T2 : 1 / (Ns : ℝ) ^ 2 ≤ 16 / (T : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (Ns : ℝ)) hinv_T 2
    linarith [show (1 / (Ns : ℝ)) ^ 2 = 1 / (Ns : ℝ) ^ 2 by ring,
      show (4 / (T : ℝ)) ^ 2 = 16 / (T : ℝ) ^ 2 by ring]
  have hlog_le : Real.log (Ns : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log hNs_pos (by exact_mod_cast hNs_le_T)
  have hlog_nn : 0 ≤ Real.log (Ns : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Ns))
  have hlog3 : Real.log (Ns : ℝ) ^ 3 ≤ Real.log (T : ℝ) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hlog_le 3
  have hdet : L ^ 2 * D ^ 2 / (Ns : ℝ) ^ 2 ≤ 16 * (L ^ 2 * D ^ 2 / (T : ℝ) ^ 2) := by
    rw [show L ^ 2 * D ^ 2 / (Ns : ℝ) ^ 2 = (L ^ 2 * D ^ 2) * (1 / (Ns : ℝ) ^ 2) by ring,
      show 16 * (L ^ 2 * D ^ 2 / (T : ℝ) ^ 2) = (L ^ 2 * D ^ 2) * (16 / (T : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hinv_T2 (by positivity)
  have hnoi : σ ^ 2 * Real.log (Ns : ℝ) ^ 3 / (Ns : ℝ) ≤
      16 * (σ ^ 2 * Real.log (T : ℝ) ^ 3 / (T : ℝ)) := by
    have h1 : σ ^ 2 * Real.log (Ns : ℝ) ^ 3 / (Ns : ℝ) ≤
        4 * (σ ^ 2 * Real.log (T : ℝ) ^ 3 / (T : ℝ)) := by
      calc σ ^ 2 * Real.log (Ns : ℝ) ^ 3 / (Ns : ℝ)
          = (σ ^ 2 * Real.log (Ns : ℝ) ^ 3) * (1 / (Ns : ℝ)) := by ring
        _ ≤ (σ ^ 2 * Real.log (T : ℝ) ^ 3) * (4 / (T : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog3 (sq_nonneg σ)) hinv_T (by positivity)
              (mul_nonneg (sq_nonneg σ) (pow_nonneg (le_trans hlog_nn hlog_le) 3))
        _ = 4 * (σ ^ 2 * Real.log (T : ℝ) ^ 3 / (T : ℝ)) := by ring
    have hnn : 0 ≤ σ ^ 2 * Real.log (T : ℝ) ^ 3 / (T : ℝ) :=
      div_nonneg (mul_nonneg (sq_nonneg σ) (pow_nonneg (le_trans hlog_nn hlog_le) 3)) hT_pos.le
    linarith
  linarith

/-- **Fixed-query budget of the doubling wrapper (Appendix F.1)**: `rrsegFixedQueryMethod` uses
2 stochastic oracle queries per iteration, so $T$ RRSEG iterations use $2 T$ oracle queries in
total, and the completed stages $0, \dots, s$ use $2 \sum_{j=0}^s N_j$ queries. -/
theorem rrsegDoubling_queries_per_iter (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (N₀ s T : ℕ) :
    (rrsegFixedQueryMethod H).queriesPerIter = 2 ∧
      (rrsegFixedQueryMethod H).queriesPerIter * T = 2 * T ∧
      ∑ j ∈ Finset.range (s + 1), 2 * rrsegDoublingHorizon N₀ j =
        2 * rrsegDoublingTotalIters N₀ s := by
  refine ⟨rfl, rfl, ?_⟩
  rw [rrsegDoublingTotalIters_apply, Finset.mul_sum]

end AnytimeDoubling

/-! ### 4. Joint Non-Vacuity Instantiation of RRSEG on Problem 3 -/

section BenchmarkInstantiation

/-- Even and odd coordinate projections on the infinite product probability space of
`problem3SeedLaw` satisfy `IsRRSEGSampleSeq`. -/
theorem problem3_isRRSEGSampleSeq :
    IsRRSEGSampleSeq (Measure.infinitePi (fun _ : ℕ ↦ problem3SeedLaw)) problem3SeedLaw
      (fun k (ω : ℕ → Problem3Seed) ↦ ω (2 * k))
      (fun k (ω : ℕ → Problem3Seed) ↦ ω (2 * k + 1)) :=
  isRRSEGSampleSeq_infinitePi problem3SeedLaw

/-- Joint non-vacuity instantiation of RRSEG (`rrseg_explicit_corollary` and
`rrseg_explicit_asymptotic_rate`) on the two-dimensional composite monotone inclusion benchmark
(Problem 3) over `Measure.infinitePi (fun _ : ℕ ↦ problem3SeedLaw)` for every horizon $N \ge 19$.
-/
theorem problem3_rrseg_explicit_convergence {N : ℕ} (hN : 19 ≤ N) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ problem3SeedLaw)
    let a₀ := rrsegExplicitA0 1 N
    let Q := rrsegExplicitQ N
    let m := rrsegExplicitM N
    let zHat : (ℕ → Problem3Seed) → R2 := fun ω ↦
      rrsegOutput problem3Oracle problem3A problem3Z0 a₀ (rrsegPowerEta 1 Q (1 / 3) a₀)
        (rrsegPowerLam 1 Q (1 / 3) a₀) (fun j ↦ ω (2 * j)) (fun j ↦ ω (2 * j + 1)) 1 N m
    Real.sqrt (∫ ω, residual problem3F problem3A (zHat ω) ^ 2 ∂P) ≤
        36 * Real.sqrt 2 * 1 * (2 * Real.sqrt 2) / (N : ℝ) +
          324 * Real.sqrt 2 * 1 * (2 * Real.sqrt 2) / (N : ℝ) ^ 2 *
            (Real.sqrt 2 - 1 + 77 / 32) +
          Real.sqrt 2 * Real.sqrt (53 / 200) / Real.sqrt (m : ℝ) +
          Real.sqrt (53 / 200) * Real.sqrt (5 / (2 * (Q + 1))) *
            (Real.log ((N : ℝ) / 18) + Real.sqrt 2 + 9 / 4) ∧
      ∫ ω, residual problem3F problem3A (zHat ω) ^ 2 ∂P ≤
        35000 * (1 ^ 2 * (2 * Real.sqrt 2) ^ 2 / (N : ℝ) ^ 2 +
          Real.sqrt (53 / 200) ^ 2 * Real.log (N : ℝ) ^ 3 / (N : ℝ)) :=
  ⟨rrseg_explicit_corollary problem3_isMonotoneLipschitzInclusion
      problem3_isUnbiasedBoundedOracle problem3_isRRSEGSampleSeq hN,
    rrseg_explicit_asymptotic_rate problem3_isMonotoneLipschitzInclusion
      problem3_isUnbiasedBoundedOracle problem3_isRRSEGSampleSeq hN⟩

end BenchmarkInstantiation

end Papers.arxiv_2609_35631
