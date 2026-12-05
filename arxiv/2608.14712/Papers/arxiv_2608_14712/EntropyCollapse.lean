module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2608_14712.ClassicalMetrics
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic

/-!
# Entropy Chain Rule, Entropy Inversion, Checkpoint Collapse, and Dispersion vs. Majorization

Formalizes the Shannon entropy decomposition under the sink-content factorization, universal
entropy-inversion existence and exact $D = 3$ witness, sharpness boundaries, checkpoint collapse
dynamics, and the majorization versus content log-ratio dispersion counterexample.

## Main declarations

* `shannonEntropy_sinkEmbed`, `shannonEntropy_eq_binEntropy_add_sinkDrop`: exact chain rule
  $H(s, (1 - s)\pi) = H_b(s) + (1 - s) H(\pi)$ (`eq:entropy-inversion-chain-rule`).
* `exists_entropy_inversion`, `entropyWitnessP`, `entropyWitnessQ`: entropy inversion under sink
  removal for every $D \ge 3$ and the explicit $D = 3$ rational witness (`prop:entropy`).
* `sinkDrop_dim_two_entropy_zero`, `shannonEntropy_sub_eq_of_sink_eq`,
  `CAc_sinkEmbed_independent`: sharpness and scope remarks (`app:incoherence`).
* `checkpointEntropyFun`, `checkpointThreshold`, `checkpoint_const_content_entropy_lt`,
  `uniformSinkPath`, `sSup_uniformSinkPath_collapse`, `exists_uniformSinkPath_collapse_gt`:
  checkpoint entropy decomposition and sink-only collapse (`cor:checkpoint`).
* `schurWitnessP`, `schurWitnessQ`, `schurWitnessQ_majorizedBy_schurWitnessP`,
  `norm_clr_schurWitnessP_lt_schurWitnessQ`: non-Schur-convexity counterexample (`rem:schur`).

## Source correspondence

Formalizes `prop:entropy` (`main.tex:148-154`, `appendix.tex:444-627`), `cor:checkpoint`
(`main.tex:227-232`, `appendix.tex:2667-2880`), and `rem:schur` (`appendix.tex:2882-2884`) in
`arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open scoped Topology

/-! ### Entropy chain rule and basic simplex entropy properties -/

/-- Shannon entropy vanishes identically on the $1$-part open simplex $\mathcal{S}^1$. -/
theorem shannonEntropy_dim_one (p : OpenSimplex 1) : shannonEntropy p.toClosedSimplex = 0 := by
  have hp0 : p.1 0 = 1 := by simpa [Fin.sum_univ_one] using p.sum_eq_one
  rw [shannonEntropy_def]
  simp [hp0]

/-- Shannon entropy is strictly positive on $\mathcal{S}^D$ whenever $2 \le D$. -/
theorem shannonEntropy_pos {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    0 < shannonEntropy p.toClosedSimplex := by
  rw [shannonEntropy_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [OpenSimplex.coe_toClosedSimplex, Real.negMulLog]
  nlinarith [p.pos i, Real.log_neg (p.pos i) (p.lt_one hD i)]

/-- Shannon entropy of the uniform composition $e_D$ equals $\log D$. -/
theorem shannonEntropy_uniformComp {D : ℕ} (hD : 1 ≤ D) :
    shannonEntropy (uniformComp D hD).toClosedSimplex = Real.log D := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [shannonEntropy_def]
  simp only [OpenSimplex.coe_toClosedSimplex, uniformComp_apply, Real.negMulLog, Real.log_inv,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Entropy inversion chain rule** (`eq:entropy-inversion-chain-rule`):
$H(s, (1 - s)\pi) = H_b(s) + (1 - s) H(\pi)$. -/
theorem shannonEntropy_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    shannonEntropy (sinkEmbed hD hs0 hs1 π).toClosedSimplex =
      Real.binEntropy s + (1 - s) * shannonEntropy π.toClosedSimplex := by
  rw [shannonEntropy_def, shannonEntropy_def]
  simp only [OpenSimplex.coe_toClosedSimplex]
  rw [sum_fin_eq_zero_add_content hD, sinkEmbed_zero]
  simp_rw [sinkEmbed_content, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, π.sum_eq_one, one_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Pointwise sink-content entropy decomposition on `OpenSimplex D` for $2 \le D$. -/
theorem shannonEntropy_eq_binEntropy_add_sinkDrop {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    shannonEntropy p.toClosedSimplex =
      Real.binEntropy (p.1 ⟨0, by omega⟩) +
        (1 - p.1 ⟨0, by omega⟩) * shannonEntropy (sinkDrop hD p).toClosedSimplex := by
  have h := shannonEntropy_sinkEmbed hD (p.pos ⟨0, by omega⟩) (p.lt_one hD ⟨0, by omega⟩)
    (sinkDrop hD p)
  rwa [sinkEmbed_sinkDrop] at h

/-- On $\mathcal{S}^2$, Shannon entropy reduces to binary entropy of coordinate `0`. -/
theorem shannonEntropy_dim_two (p : OpenSimplex 2) :
    shannonEntropy p.toClosedSimplex = Real.binEntropy (p.1 0) := by
  simpa [shannonEntropy_dim_one] using shannonEntropy_eq_binEntropy_add_sinkDrop (by omega) p

/-! ### Entropy inversion under sink removal (`prop:entropy`) -/

private noncomputable def tailSpikedContent {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < (m : ℝ)⁻¹) : OpenSimplex m :=
  ⟨WithLp.toLp 2 (fun j : Fin m ↦ if j.1 = 0 then 1 - ((m - 1 : ℕ) : ℝ) * ε else ε),
    ⟨fun j ↦ by
      rw [PiLp.toLp_apply]
      split_ifs
      · have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have hmε : (m : ℝ) * ε < 1 := by
          have h := mul_lt_mul_of_pos_left hε1 hmpos
          rwa [mul_inv_cancel₀ hmpos.ne'] at h
        nlinarith
      · exact hε0,
     by
      have hcoord : (∑ j : Fin m, (WithLp.toLp 2 (fun j : Fin m ↦
          if j.1 = 0 then 1 - ((m - 1 : ℕ) : ℝ) * ε else ε) :
            EuclideanSpace ℝ (Fin m)) j) =
          ∑ j : Fin m, if j.1 = 0 then 1 - ((m - 1 : ℕ) : ℝ) * ε else ε :=
        Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.toLp_apply]
      rw [hcoord, sum_fin_eq_zero_add_content hm]
      simp only [val_contentIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩⟩

private lemma shannonEntropy_tailSpikedContent {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < (m : ℝ)⁻¹) :
    shannonEntropy (tailSpikedContent hm hε0 hε1).toClosedSimplex =
      Real.negMulLog (1 - ((m - 1 : ℕ) : ℝ) * ε) + ((m - 1 : ℕ) : ℝ) * Real.negMulLog ε := by
  rw [shannonEntropy_def, sum_fin_eq_zero_add_content hm]
  simp only [OpenSimplex.coe_toClosedSimplex, tailSpikedContent, PiLp.toLp_apply, val_contentIdx,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Entropy inversion under sink removal** (`prop:entropy`): for every $D \ge 3$, there exist
compositions $p, q \in \mathcal{S}^D$ with $H(p) < H(q)$ yet $H(p') > H(q')$. -/
theorem exists_entropy_inversion {D : ℕ} (hD : 3 ≤ D) :
    ∃ p q : OpenSimplex D,
      shannonEntropy p.toClosedSimplex < shannonEntropy q.toClosedSimplex ∧
        shannonEntropy (sinkDrop (by omega) p).toClosedSimplex >
          shannonEntropy (sinkDrop (by omega) q).toClosedSimplex := by
  have hm : 2 ≤ D - 1 := by omega
  let m : ℕ := D - 1
  let η : ℝ → ℝ := fun ε ↦
    Real.negMulLog (1 - ((m - 1 : ℕ) : ℝ) * ε) + ((m - 1 : ℕ) : ℝ) * Real.negMulLog ε
  have hη_cont : Continuous η := by
    refine (Real.continuous_negMulLog.comp ?_).add
      (continuous_const.mul Real.continuous_negMulLog)
    exact continuous_const.sub (continuous_const.mul continuous_id)
  have hη_tend : Filter.Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hη_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [η])
  have hmpos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hmem_ε : Set.Ioo (0 : ℝ) (m : ℝ)⁻¹ ∩ η ⁻¹' Set.Iio (Real.log 2) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsGT hmpos) (hη_tend (Iio_mem_nhds (Real.log_pos one_lt_two)))
  rcases Filter.nonempty_of_mem hmem_ε with ⟨ε, ⟨hε0, hε1⟩, hη_lt⟩
  let πp : OpenSimplex (D - 1) := uniformComp (D - 1) (by omega)
  let πq : OpenSimplex (D - 1) := tailSpikedContent hm hε0 hε1
  let q : OpenSimplex D := sinkEmbed (by omega) (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1) πq
  have hq_pos : 0 < shannonEntropy q.toClosedSimplex := by
    rw [shannonEntropy_sinkEmbed, Real.binEntropy_two_inv]
    nlinarith [shannonEntropy_pos hm πq, Real.log_pos one_lt_two]
  let g : ℝ → ℝ := fun s ↦ Real.binEntropy s + (1 - s) * shannonEntropy πp.toClosedSimplex
  have hg_cont : Continuous g :=
    Real.binEntropy_continuous.add ((continuous_const.sub continuous_id).mul continuous_const)
  have hg_tend : Filter.Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [g])
  have hmem_s : Set.Ioo (0 : ℝ) 1 ∩ g ⁻¹' Set.Iio (shannonEntropy q.toClosedSimplex) ∈
      𝓝[<] (1 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one) (hg_tend (Iio_mem_nhds hq_pos))
  rcases Filter.nonempty_of_mem hmem_s with ⟨s, ⟨hs0, hs1⟩, hs_lt⟩
  let p : OpenSimplex D := sinkEmbed (by omega) hs0 hs1 πp
  refine ⟨p, q, by simpa [p, g, shannonEntropy_sinkEmbed] using hs_lt, ?_⟩
  rw [show sinkDrop (by omega) p = πp from sinkDrop_sinkEmbed (by omega) hs0 hs1 πp,
    show sinkDrop (by omega) q = πq from sinkDrop_sinkEmbed (by omega) _ _ πq]
  have hπp_ge : Real.log 2 ≤ shannonEntropy πp.toClosedSimplex := by
    rw [shannonEntropy_uniformComp (by omega)]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  exact lt_of_lt_of_le (shannonEntropy_tailSpikedContent hm hε0 hε1 ▸ hη_lt) hπp_ge

/-- Coordinate `0` of $\mathrm{clr}_2(u)$ equals $\frac{1}{2} \log(u_0 / u_1)$. -/
theorem clr_fin2_apply_zero (u : OpenSimplex 2) :
    (clr u).1 0 = (2⁻¹ : ℝ) * Real.log (u.1 0 / u.1 1) := by
  rw [clr_apply, Fin.sum_univ_two, Real.log_div (u.pos 0).ne' (u.pos 1).ne']
  norm_num; ring

/-- Coordinate `1` of $\mathrm{clr}_2(u)$ equals $-\frac{1}{2} \log(u_0 / u_1)$. -/
theorem clr_fin2_apply_one (u : OpenSimplex 2) :
    (clr u).1 1 = -((2⁻¹ : ℝ) * Real.log (u.1 0 / u.1 1)) := by
  rw [clr_apply, Fin.sum_univ_two, Real.log_div (u.pos 0).ne' (u.pos 1).ne']
  norm_num; ring

/-- Euclidean norm of $\mathrm{clr}_2(u)$ equals $|\log(u_0 / u_1)| / \sqrt{2}$. -/
theorem norm_clr_fin2 (u : OpenSimplex 2) :
    ‖(clr u).1‖ = |Real.log (u.1 0 / u.1 1)| / Real.sqrt 2 := by
  have hsq : ‖(clr u).1‖ ^ 2 = (|Real.log (u.1 0 / u.1 1)| / Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, clr_fin2_apply_zero, clr_fin2_apply_one,
      div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    ring
  nlinarith [norm_nonneg (clr u).1,
    show 0 ≤ |Real.log (u.1 0 / u.1 1)| / Real.sqrt 2 by positivity]

private noncomputable def mkSimplex3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) : OpenSimplex 3 :=
  ⟨WithLp.toLp 2 ![a, b, c],
    ⟨fun i ↦ by fin_cases i <;> simp [ha, hb, hc],
     by simp [Fin.sum_univ_three, hsum]⟩⟩

private lemma mkSimplex3_zero (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) : (mkSimplex3 a b c ha hb hc hsum).1 0 = a := by
  rw [mkSimplex3, PiLp.toLp_apply]; rfl

private lemma mkSimplex3_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) : (mkSimplex3 a b c ha hb hc hsum).1 1 = b := by
  rw [mkSimplex3, PiLp.toLp_apply]; rfl

private lemma mkSimplex3_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) : (mkSimplex3 a b c ha hb hc hsum).1 2 = c := by
  rw [mkSimplex3, PiLp.toLp_apply]; rfl

private lemma contentIdx_dim3_zero : contentIdx (by omega : 2 ≤ 3) 0 = 1 :=
  Fin.ext (by simp)

private lemma contentIdx_dim3_one : contentIdx (by omega : 2 ≤ 3) 1 = 2 :=
  Fin.ext (by simp)

/-- Explicit $D = 3$ entropy-inversion witness $P = (19/20, 1/40, 1/40)$ (`prop:entropy`). -/
noncomputable def entropyWitnessP : OpenSimplex 3 :=
  mkSimplex3 (19 / 20) (1 / 40) (1 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit $D = 3$ entropy-inversion witness $Q = (1/2, 999/2000, 1/2000)$ (`prop:entropy`). -/
noncomputable def entropyWitnessQ : OpenSimplex 3 :=
  mkSimplex3 (1 / 2) (999 / 2000) (1 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem entropyWitnessP_zero : entropyWitnessP.1 0 = 19 / 20 :=
  mkSimplex3_zero _ _ _ _ _ _ _
@[simp] theorem entropyWitnessP_one : entropyWitnessP.1 1 = 1 / 40 :=
  mkSimplex3_one _ _ _ _ _ _ _
@[simp] theorem entropyWitnessP_two : entropyWitnessP.1 2 = 1 / 40 :=
  mkSimplex3_two _ _ _ _ _ _ _

@[simp] theorem entropyWitnessQ_zero : entropyWitnessQ.1 0 = 1 / 2 :=
  mkSimplex3_zero _ _ _ _ _ _ _
@[simp] theorem entropyWitnessQ_one : entropyWitnessQ.1 1 = 999 / 2000 :=
  mkSimplex3_one _ _ _ _ _ _ _
@[simp] theorem entropyWitnessQ_two : entropyWitnessQ.1 2 = 1 / 2000 :=
  mkSimplex3_two _ _ _ _ _ _ _

/-- Removing the sink from $P$ yields the uniform binary composition $(1/2, 1/2)$. -/
@[simp]
theorem sinkDrop_entropyWitnessP :
    sinkDrop (by omega) entropyWitnessP = uniformComp 2 (by omega) := by
  ext j
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [sinkDrop_apply, contentIdx_dim3_zero, hz, entropyWitnessP_one, entropyWitnessP_zero,
      uniformComp_apply]
    norm_num
  · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one, sinkDrop_apply, contentIdx_dim3_one, hz,
      entropyWitnessP_two, entropyWitnessP_zero, uniformComp_apply]
    norm_num

/-- Coordinate `0` of $Q'$ equals $999/1000$. -/
theorem sinkDrop_entropyWitnessQ_zero :
    (sinkDrop (by omega) entropyWitnessQ).1 0 = 999 / 1000 := by
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  rw [sinkDrop_apply, contentIdx_dim3_zero, hz, entropyWitnessQ_one, entropyWitnessQ_zero]
  norm_num

/-- Coordinate `1` of $Q'$ equals $1/1000$. -/
theorem sinkDrop_entropyWitnessQ_one :
    (sinkDrop (by omega) entropyWitnessQ).1 1 = 1 / 1000 := by
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  rw [sinkDrop_apply, contentIdx_dim3_one, hz, entropyWitnessQ_two, entropyWitnessQ_zero]
  norm_num

/-- Exact bound $H(P) < \log 2$ for the $D = 3$ witness (`prop:entropy`). -/
theorem shannonEntropy_entropyWitnessP_lt_log_two :
    shannonEntropy entropyWitnessP.toClosedSimplex < Real.log 2 := by
  have hexp_pow : (20 / 19 : ℝ) ^ 19 < 3 := by
    have h1 : (20 / 19 : ℝ) ≤ Real.exp (1 / 19) := by
      linarith [Real.add_one_le_exp (1 / 19 : ℝ)]
    have hpow : (20 / 19 : ℝ) ^ 19 ≤ Real.exp (1 / 19) ^ 19 :=
      pow_le_pow_left₀ (by norm_num) h1 19
    have heq : Real.exp (1 / 19) ^ 19 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    exact hpow.trans_lt (heq ▸ Real.exp_one_lt_three)
  have hprod_lt : (40 : ℝ) * (20 / 19 : ℝ) ^ 19 < (2 : ℝ) ^ 20 := by
    linarith [show (120 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
  have hlog_lt : Real.log (40 * (20 / 19 : ℝ) ^ 19) < 20 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hprod_lt
  have hH : shannonEntropy entropyWitnessP.toClosedSimplex =
      (20 : ℝ)⁻¹ * Real.log (40 * (20 / 19 : ℝ) ^ 19) := by
    rw [shannonEntropy_def, Fin.sum_univ_three]
    simp only [OpenSimplex.coe_toClosedSimplex, entropyWitnessP_zero, entropyWitnessP_one,
      entropyWitnessP_two, Real.negMulLog]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [hH]
  linarith

/-- Exact bound $\log 2 < H(Q)$ for the $D = 3$ witness (`prop:entropy`). -/
theorem log_two_lt_shannonEntropy_entropyWitnessQ :
    Real.log 2 < shannonEntropy entropyWitnessQ.toClosedSimplex := by
  have hdec := shannonEntropy_eq_binEntropy_add_sinkDrop (by omega : 2 ≤ 3) entropyWitnessQ
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have hdrop : shannonEntropy (sinkDrop (by omega) entropyWitnessQ).toClosedSimplex =
      Real.binEntropy (999 / 1000) := by
    rw [shannonEntropy_dim_two, sinkDrop_entropyWitnessQ_zero]
  have hpos : 0 < Real.binEntropy (999 / 1000) :=
    Real.binEntropy_pos (by norm_num) (by norm_num)
  have hhalf : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    simp [one_div]
  rw [hdec, hz, entropyWitnessQ_zero, hdrop, hhalf]
  linarith

/-- Entropy ordering $H(P) < H(Q)$ on the explicit $D = 3$ witness (`prop:entropy`). -/
theorem shannonEntropy_entropyWitnessP_lt_entropyWitnessQ :
    shannonEntropy entropyWitnessP.toClosedSimplex <
      shannonEntropy entropyWitnessQ.toClosedSimplex :=
  shannonEntropy_entropyWitnessP_lt_log_two.trans log_two_lt_shannonEntropy_entropyWitnessQ

/-- Sink-dropped entropy of $P$ equals $\log 2$ (`prop:entropy`). -/
theorem shannonEntropy_sinkDrop_entropyWitnessP :
    shannonEntropy (sinkDrop (by omega) entropyWitnessP).toClosedSimplex = Real.log 2 := by
  rw [sinkDrop_entropyWitnessP, shannonEntropy_uniformComp]
  norm_num

/-- Reversed sink-dropped entropy ordering $H(Q') < H(P')$ on the $D = 3$ witness
(`prop:entropy`). -/
theorem shannonEntropy_sinkDrop_entropyWitnessQ_lt :
    shannonEntropy (sinkDrop (by omega) entropyWitnessQ).toClosedSimplex <
      shannonEntropy (sinkDrop (by omega) entropyWitnessP).toClosedSimplex := by
  rw [shannonEntropy_dim_two, sinkDrop_entropyWitnessQ_zero,
    shannonEntropy_sinkDrop_entropyWitnessP]
  exact Real.binEntropy_lt_log_two.mpr (by norm_num)

/-- Content Aitchison concentration of $P$ vanishes (`prop:entropy`). -/
theorem CAc_entropyWitnessP : CAc (by omega) entropyWitnessP = 0 := by
  rw [CAc_eq_zero_iff, sinkDrop_entropyWitnessP]

/-- Content Aitchison concentration of $Q$ equals $\log 999 / \sqrt{2}$ (`prop:entropy`). -/
theorem CAc_entropyWitnessQ : CAc (by omega) entropyWitnessQ = Real.log 999 / Real.sqrt 2 := by
  rw [CAc_def, norm_clr_fin2, sinkDrop_entropyWitnessQ_zero, sinkDrop_entropyWitnessQ_one]
  have hdiv : ((999 / 1000 : ℝ) / (1 / 1000)) = 999 := by norm_num
  rw [hdiv, abs_of_nonneg (Real.log_nonneg (by norm_num))]

/-! ### Sharpness and scope of entropy inversion (`app:incoherence`) -/

/-- For $D = 2$, every sink-dropped composition lies in $\mathcal{S}^1$, so its entropy is `0`. -/
theorem sinkDrop_dim_two_entropy_zero (p q : OpenSimplex 2) :
    shannonEntropy (sinkDrop (by omega) p).toClosedSimplex = 0 ∧
      shannonEntropy (sinkDrop (by omega) q).toClosedSimplex = 0 :=
  ⟨shannonEntropy_dim_one _, shannonEntropy_dim_one _⟩

/-- Equal sink mass equates full-row entropy difference to $(1 - s)$ times content-entropy
difference (`app:incoherence`). -/
theorem shannonEntropy_sub_eq_of_sink_eq {D : ℕ} (hD : 2 ≤ D) {p q : OpenSimplex D}
    (hs : p.1 ⟨0, by omega⟩ = q.1 ⟨0, by omega⟩) :
    shannonEntropy p.toClosedSimplex - shannonEntropy q.toClosedSimplex =
      (1 - p.1 ⟨0, by omega⟩) *
        (shannonEntropy (sinkDrop hD p).toClosedSimplex -
          shannonEntropy (sinkDrop hD q).toClosedSimplex) := by
  rw [shannonEntropy_eq_binEntropy_add_sinkDrop hD p,
    shannonEntropy_eq_binEntropy_add_sinkDrop hD q, hs]
  ring

/-- Equal sink mass forbids entropy inversion (`app:incoherence`). -/
theorem shannonEntropy_lt_iff_sinkDrop_lt_of_sink_eq {D : ℕ} (hD : 2 ≤ D) {p q : OpenSimplex D}
    (hs : p.1 ⟨0, by omega⟩ = q.1 ⟨0, by omega⟩) :
    shannonEntropy p.toClosedSimplex < shannonEntropy q.toClosedSimplex ↔
      shannonEntropy (sinkDrop hD p).toClosedSimplex <
        shannonEntropy (sinkDrop hD q).toClosedSimplex := by
  have hpos : 0 < 1 - p.1 ⟨0, by omega⟩ := sub_pos.mpr (p.lt_one hD ⟨0, by omega⟩)
  have hsub := shannonEntropy_sub_eq_of_sink_eq hD hs
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Content Aitchison concentration $C_A^\perp(s, (1 - s)\pi) = \|\mathrm{clr}_{D-1}(\pi)\|_2$ is
independent of the sink mass $s \in (0, 1)$ (`app:incoherence`). -/
theorem CAc_sinkEmbed_independent {D : ℕ} (hD : 2 ≤ D) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (π : OpenSimplex (D - 1)) :
    CAc hD (sinkEmbed hD hs0 hs1 π) = CAc hD (sinkEmbed hD ht0 ht1 π) ∧
      CAc hD (sinkEmbed hD hs0 hs1 π) = ‖(clr π).1‖ := by
  rw [CAc_sinkEmbed, CAc_sinkEmbed]
  exact ⟨rfl, rfl⟩

/-- $C_A^\perp$ does not equal the full-row CLR norm $\|\mathrm{clr}_D(p)\|_2$ in general
(`app:incoherence`). -/
theorem exists_CAc_ne_norm_clr :
    ∃ p : OpenSimplex 3, CAc (by omega) p ≠ ‖(clr p).1‖ := by
  refine ⟨entropyWitnessP, ?_⟩
  rw [CAc_entropyWitnessP]
  have hne : entropyWitnessP ≠ uniformComp 3 (by omega) := fun h ↦ by
    have h0 := congrArg (fun x : OpenSimplex 3 ↦ x.1 0) h
    simp at h0; norm_num at h0
  have hclr : 0 < ‖(clr entropyWitnessP).1‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hne (clr_injective (by rw [clr_uniformComp]; exact Subtype.ext h0))
  exact hclr.ne

/-- $C_A^\perp$ depends on which coordinate is designated as the sink (`app:incoherence`). -/
theorem exists_CAc_not_sink_perm_invariant :
    ∃ (p : OpenSimplex 3) (σ : Equiv.Perm (Fin 3)),
      CAc (by omega) (permuteComp σ p) ≠ CAc (by omega) p := by
  refine ⟨entropyWitnessP, Equiv.swap 0 1, ?_⟩
  rw [CAc_entropyWitnessP, ne_eq, CAc_eq_zero_iff]
  intro h
  have h0 := congrArg (fun x : OpenSimplex 2 ↦ x.1 0) h
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  rw [sinkDrop_apply, contentIdx_dim3_zero, hz, permuteComp_apply, permuteComp_apply,
    Equiv.swap_inv, Equiv.swap_apply_right, Equiv.swap_apply_left, uniformComp_apply,
    entropyWitnessP_zero, entropyWitnessP_one] at h0
  norm_num at h0

/-! ### Checkpoint entropy decomposition and sink-only collapse (`cor:checkpoint`) -/

/-- Checkpoint entropy profile $f_\pi(s) = H_b(s) + (1 - s) H(\pi)$ for fixed content $\pi$
(`cor:checkpoint`). -/
noncomputable def checkpointEntropyFun {D : ℕ} (π : OpenSimplex (D - 1)) (s : ℝ) : ℝ :=
  Real.binEntropy s + (1 - s) * shannonEntropy π.toClosedSimplex

/-- Definition of `checkpointEntropyFun`. -/
theorem checkpointEntropyFun_def {D : ℕ} (π : OpenSimplex (D - 1)) (s : ℝ) :
    checkpointEntropyFun π s = Real.binEntropy s + (1 - s) * shannonEntropy π.toClosedSimplex := by
  rw [checkpointEntropyFun]

/-- On $(0, 1)$, `checkpointEntropyFun π s` equals $H(s, (1 - s)\pi)$. -/
theorem shannonEntropy_sinkEmbed_eq_checkpointEntropyFun {D : ℕ} (hD : 2 ≤ D) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) :
    shannonEntropy (sinkEmbed hD hs0 hs1 π).toClosedSimplex = checkpointEntropyFun π s := by
  rw [shannonEntropy_sinkEmbed, checkpointEntropyFun_def]

/-- Unique checkpoint threshold $\theta_\pi = (1 + \exp(H(\pi)))^{-1}$ (`cor:checkpoint`). -/
noncomputable def checkpointThreshold {D : ℕ} (π : OpenSimplex (D - 1)) : ℝ :=
  (1 + Real.exp (shannonEntropy π.toClosedSimplex))⁻¹

/-- Definition of `checkpointThreshold`. -/
theorem checkpointThreshold_def {D : ℕ} (π : OpenSimplex (D - 1)) :
    checkpointThreshold π = (1 + Real.exp (shannonEntropy π.toClosedSimplex))⁻¹ := by
  rw [checkpointThreshold]

/-- Strict positivity of `checkpointThreshold`. -/
theorem checkpointThreshold_pos {D : ℕ} (π : OpenSimplex (D - 1)) :
    0 < checkpointThreshold π := by
  rw [checkpointThreshold_def]; positivity

/-- Upper bound `checkpointThreshold π < 1` for every content composition. -/
theorem checkpointThreshold_lt_one {D : ℕ} (π : OpenSimplex (D - 1)) :
    checkpointThreshold π < 1 := by
  rw [checkpointThreshold_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (shannonEntropy π.toClosedSimplex)])

/-- For $D \ge 3$, `checkpointThreshold π < 1 / 2` (`cor:checkpoint`). -/
theorem checkpointThreshold_lt_half {D : ℕ} (hD : 3 ≤ D) (π : OpenSimplex (D - 1)) :
    checkpointThreshold π < 2⁻¹ := by
  rw [checkpointThreshold_def]
  have hexp : 1 < Real.exp (shannonEntropy π.toClosedSimplex) :=
    Real.one_lt_exp_iff.mpr (shannonEntropy_pos (by omega) π)
  exact inv_lt_inv₀ (by linarith) (by norm_num) |>.mpr (by linarith)

/-- Derivative of `checkpointEntropyFun π` away from `0` and `1`. -/
theorem hasDerivAt_checkpointEntropyFun {D : ℕ} (π : OpenSimplex (D - 1)) {s : ℝ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    HasDerivAt (checkpointEntropyFun π)
      (Real.log (1 - s) - Real.log s - shannonEntropy π.toClosedSimplex) s := by
  have hfun : checkpointEntropyFun π =
      fun x ↦ Real.binEntropy x + (1 - x) * shannonEntropy π.toClosedSimplex := by
    ext x; exact checkpointEntropyFun_def π x
  rw [hfun]
  have hbin := Real.hasDerivAt_binEntropy hs0 hs1
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) * shannonEntropy π.toClosedSimplex)
      ((0 - 1) * shannonEntropy π.toClosedSimplex) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const _
  convert hbin.add hlin using 1; ring

private lemma continuous_checkpointEntropyFun {D : ℕ} (π : OpenSimplex (D - 1)) :
    Continuous (checkpointEntropyFun π) := by
  have hfun : checkpointEntropyFun π =
      fun x ↦ Real.binEntropy x + (1 - x) * shannonEntropy π.toClosedSimplex := by
    ext x; exact checkpointEntropyFun_def π x
  rw [hfun]
  exact Real.binEntropy_continuous.add ((continuous_const.sub continuous_id).mul continuous_const)

private lemma deriv_checkpointEntropyFun_pos {D : ℕ} (π : OpenSimplex (D - 1)) {s : ℝ}
    (hs0 : 0 < s) (hs_lt : s < checkpointThreshold π) :
    0 < deriv (checkpointEntropyFun π) s := by
  have hs1 : s < 1 := hs_lt.trans (checkpointThreshold_lt_one π)
  rw [(hasDerivAt_checkpointEntropyFun π hs0.ne' hs1.ne).deriv]
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  rw [← Real.log_div h1s.ne' hs0.ne', sub_pos, ← Real.exp_lt_exp, Real.exp_log (div_pos h1s hs0),
    lt_div_iff₀ hs0]
  have hpos : 0 < 1 + Real.exp (shannonEntropy π.toClosedSimplex) := by positivity
  rw [checkpointThreshold_def] at hs_lt
  have hmul : s * (1 + Real.exp (shannonEntropy π.toClosedSimplex)) < 1 := by
    have h := mul_lt_mul_of_pos_right hs_lt hpos
    rwa [inv_mul_cancel₀ hpos.ne'] at h
  linarith

private lemma deriv_checkpointEntropyFun_neg {D : ℕ} (π : OpenSimplex (D - 1)) {s : ℝ}
    (hs_gt : checkpointThreshold π < s) (hs1 : s < 1) :
    deriv (checkpointEntropyFun π) s < 0 := by
  have hs0 : 0 < s := (checkpointThreshold_pos π).trans hs_gt
  rw [(hasDerivAt_checkpointEntropyFun π hs0.ne' hs1.ne).deriv]
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  rw [← Real.log_div h1s.ne' hs0.ne', sub_neg, ← Real.exp_lt_exp, Real.exp_log (div_pos h1s hs0),
    div_lt_iff₀ hs0]
  have hpos : 0 < 1 + Real.exp (shannonEntropy π.toClosedSimplex) := by positivity
  rw [checkpointThreshold_def] at hs_gt
  have hmul : 1 < s * (1 + Real.exp (shannonEntropy π.toClosedSimplex)) := by
    have h := mul_lt_mul_of_pos_right hs_gt hpos
    rwa [inv_mul_cancel₀ hpos.ne'] at h
  linarith

/-- `checkpointEntropyFun π` is strictly increasing on `(0, θ_π]` (`cor:checkpoint`). -/
theorem checkpointEntropyFun_strictMonoOn {D : ℕ} (π : OpenSimplex (D - 1)) :
    StrictMonoOn (checkpointEntropyFun π) (Set.Ioc 0 (checkpointThreshold π)) := by
  refine (strictMonoOn_of_deriv_pos (convex_Icc 0 (checkpointThreshold π))
    (continuous_checkpointEntropyFun π).continuousOn fun s hs ↦ ?_).mono Set.Ioc_subset_Icc_self
  rw [interior_Icc] at hs
  exact deriv_checkpointEntropyFun_pos π hs.1 hs.2

/-- `checkpointEntropyFun π` is strictly decreasing on `[θ_π, 1)` (`cor:checkpoint`). -/
theorem checkpointEntropyFun_strictAntiOn {D : ℕ} (π : OpenSimplex (D - 1)) :
    StrictAntiOn (checkpointEntropyFun π) (Set.Ico (checkpointThreshold π) 1) := by
  refine (strictAntiOn_of_deriv_neg (convex_Icc (checkpointThreshold π) 1)
    (continuous_checkpointEntropyFun π).continuousOn fun s hs ↦ ?_).mono Set.Ico_subset_Icc_self
  rw [interior_Icc] at hs
  exact deriv_checkpointEntropyFun_neg π hs.1 hs.2

/-- `checkpointThreshold π` is the unique maximizer of `checkpointEntropyFun π` on `(0, 1)`
(`cor:checkpoint`). -/
theorem checkpointEntropyFun_unique_max {D : ℕ} (π : OpenSimplex (D - 1)) :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, s ≠ checkpointThreshold π →
      checkpointEntropyFun π s < checkpointEntropyFun π (checkpointThreshold π)) ∧
    (∃! θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, checkpointEntropyFun π s ≤ checkpointEntropyFun π θ) := by
  have hθ0 := checkpointThreshold_pos π
  have hθ1 := checkpointThreshold_lt_one π
  have hstrict : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ≠ checkpointThreshold π →
      checkpointEntropyFun π s < checkpointEntropyFun π (checkpointThreshold π) := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact checkpointEntropyFun_strictMonoOn π ⟨hs.1, hlt.le⟩ ⟨hθ0, le_rfl⟩ hlt
    · exact checkpointEntropyFun_strictAntiOn π ⟨le_rfl, hθ1⟩ ⟨hgt.le, hs.2⟩ hgt
  refine ⟨hstrict, checkpointThreshold π, ⟨⟨hθ0, hθ1⟩, fun s hs ↦ ?_⟩, fun θ hθ ↦ ?_⟩
  · by_cases hEq : s = checkpointThreshold π
    · rw [hEq]
    · exact (hstrict s hs hEq).le
  · by_contra hne
    exact absurd (hθ.2 (checkpointThreshold π) ⟨hθ0, hθ1⟩)
      (not_le_of_gt (hstrict θ hθ.1 hne))

/-- Pointwise checkpoint entropy decomposition (`eq:checkpoint-entropy-decomposition`). -/
theorem checkpoint_entropy_eq {T : Type*} {D : ℕ} (hD : 2 ≤ D) (p : T → OpenSimplex D) (t : T) :
    shannonEntropy (p t).toClosedSimplex =
      Real.binEntropy ((p t).1 ⟨0, by omega⟩) +
        (1 - (p t).1 ⟨0, by omega⟩) * shannonEntropy (sinkDrop hD (p t)).toClosedSimplex :=
  shannonEntropy_eq_binEntropy_add_sinkDrop hD (p t)

/-- Along a constant-content family $R_0(p_t) = \pi$, $\CAc(p_t) = \|\clr_{D-1}(\pi)\|_2$ is
constant (`cor:checkpoint`). -/
theorem checkpoint_const_content_CAc {T : Type*} {D : ℕ} (hD : 2 ≤ D) (p : T → OpenSimplex D)
    {π : OpenSimplex (D - 1)} (hπ : ∀ t, sinkDrop hD (p t) = π) (t : T) :
    CAc hD (p t) = ‖(clr π).1‖ := by
  rw [CAc_def, hπ t]

/-- Along a constant-content family with $D \ge 3$, increasing the sink mass above $1/2$ strictly
decreases Shannon entropy while leaving $\CAc$ unchanged (`cor:checkpoint`). -/
theorem checkpoint_const_content_entropy_lt {T : Type*} {D : ℕ} (hD : 3 ≤ D)
    (p : T → OpenSimplex D) {π : OpenSimplex (D - 1)} (hπ : ∀ t, sinkDrop (by omega) (p t) = π)
    {t u : T} (ht : 2⁻¹ ≤ (p t).1 ⟨0, by omega⟩)
    (htu : (p t).1 ⟨0, by omega⟩ < (p u).1 ⟨0, by omega⟩)
    (hu : (p u).1 ⟨0, by omega⟩ < 1) :
    shannonEntropy (p u).toClosedSimplex < shannonEntropy (p t).toClosedSimplex ∧
      CAc (by omega) (p u) = CAc (by omega) (p t) := by
  have hθ : checkpointThreshold π < 2⁻¹ := checkpointThreshold_lt_half hD π
  have hEt : shannonEntropy (p t).toClosedSimplex =
      checkpointEntropyFun π ((p t).1 ⟨0, by omega⟩) := by
    rw [checkpointEntropyFun_def, ← hπ t]; exact checkpoint_entropy_eq (by omega) p t
  have hEu : shannonEntropy (p u).toClosedSimplex =
      checkpointEntropyFun π ((p u).1 ⟨0, by omega⟩) := by
    rw [checkpointEntropyFun_def, ← hπ u]; exact checkpoint_entropy_eq (by omega) p u
  refine ⟨?_, ?_⟩
  · rw [hEu, hEt]
    exact checkpointEntropyFun_strictAntiOn π ⟨hθ.le.trans ht, htu.trans hu⟩
      ⟨hθ.le.trans (ht.trans htu.le), hu⟩ htu
  · rw [checkpoint_const_content_CAc (by omega) p hπ u,
      checkpoint_const_content_CAc (by omega) p hπ t]

/-- The uniform-content sink path $p_s = (s, (1 - s) u_{D-1}) \in \mathcal{S}^D$
(`cor:checkpoint`). -/
noncomputable def uniformSinkPath {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    OpenSimplex D :=
  sinkEmbed hD hs0 hs1 (uniformComp (D - 1) (by omega))

/-- Definition of `uniformSinkPath`. -/
theorem uniformSinkPath_def {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    uniformSinkPath hD hs0 hs1 = sinkEmbed hD hs0 hs1 (uniformComp (D - 1) (by omega)) := by
  rw [uniformSinkPath]

/-- Sink removal along `uniformSinkPath` recovers $u_{D-1}$ (`cor:checkpoint`). -/
@[simp]
theorem sinkDrop_uniformSinkPath {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    sinkDrop hD (uniformSinkPath hD hs0 hs1) = uniformComp (D - 1) (by omega) := by
  rw [uniformSinkPath_def, sinkDrop_sinkEmbed]

/-- Along `uniformSinkPath`, content Aitchison concentration vanishes identically
(`cor:checkpoint`). -/
@[simp]
theorem CAc_uniformSinkPath {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    CAc hD (uniformSinkPath hD hs0 hs1) = 0 := by
  rw [uniformSinkPath_def, CAc_sinkEmbed, clr_uniformComp, Submodule.coe_zero, norm_zero]

/-- Checkpoint threshold of $u_{D-1}$ equals $1/D$ (`cor:checkpoint`). -/
theorem checkpointThreshold_uniformComp {D : ℕ} (hD : 2 ≤ D) :
    checkpointThreshold (uniformComp (D - 1) (by omega)) = (D : ℝ)⁻¹ := by
  have hD1pos : (0 : ℝ) < (D - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [checkpointThreshold_def, shannonEntropy_uniformComp (by omega), Real.exp_log hD1pos,
    Nat.cast_sub (by omega), Nat.cast_one]
  ring_nf

/-- At $s = 1/D$, `uniformSinkPath` hits $e_D$ and has Shannon entropy $\log D$
(`cor:checkpoint`). -/
theorem shannonEntropy_uniformSinkPath_inv_dim {D : ℕ} (hD : 2 ≤ D) :
    shannonEntropy (uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega)))).toClosedSimplex =
      Real.log D := by
  have heq : uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega))) =
      uniformComp D (by omega) := by
    ext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, uniformSinkPath_def, sinkEmbed_zero, uniformComp_apply]
    · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
      have hj : contentIdx hD j = i := Fin.ext (by simp [j]; omega)
      rw [← hj, uniformSinkPath_def, sinkEmbed_content, uniformComp_apply, uniformComp_apply]
      have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hD1ne : ((D - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hD1ne ⊢
      field_simp
  rw [heq, shannonEntropy_uniformComp (by omega)]

/-- Uniform-content checkpoint entropy tends to `0` as $s \uparrow 1$ (`cor:checkpoint`). -/
theorem tendsto_checkpointEntropyFun_uniformComp_nhdsLT_one {D : ℕ} (hD : 2 ≤ D) :
    Filter.Tendsto (checkpointEntropyFun (uniformComp (D - 1) (by omega))) (𝓝[<] 1) (𝓝 0) :=
  ((continuous_checkpointEntropyFun _).tendsto 1).mono_left nhdsWithin_le_nhds |>.trans_eq
    (by simp [checkpointEntropyFun_def])

/-- Uniform-content entropy along `uniformSinkPath` tends to `0` as $s \uparrow 1$
(`cor:checkpoint`). -/
theorem tendsto_uniformSinkPath_entropy_nhdsLT_one {D : ℕ} (hD : 2 ≤ D) :
    Filter.Tendsto
      (fun s : ℝ ↦ if hs : 0 < s ∧ s < 1 then
        shannonEntropy (uniformSinkPath hD hs.1 hs.2).toClosedSimplex else 0)
      (𝓝[<] 1) (𝓝 0) := by
  refine (tendsto_checkpointEntropyFun_uniformComp_nhdsLT_one hD).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  split_ifs with hcond
  · rw [uniformSinkPath_def, shannonEntropy_sinkEmbed_eq_checkpointEntropyFun hD]
  · exact False.elim (hcond ⟨hs.1, hs.2⟩)

/-- Uniform-content entropy is strictly decreasing on $[1/D, 1)$ (`cor:checkpoint`). -/
theorem uniformSinkPath_strictAntiOn {D : ℕ} (hD : 2 ≤ D) :
    StrictAntiOn (checkpointEntropyFun (uniformComp (D - 1) (by omega))) (Set.Ico (D : ℝ)⁻¹ 1) := by
  simpa [checkpointThreshold_uniformComp hD] using
    checkpointEntropyFun_strictAntiOn (uniformComp (D - 1) (by omega))

/-- Direct `StrictAntiOn` statement for `shannonEntropy` along `uniformSinkPath` on $[1/D, 1)$
(`cor:checkpoint`). -/
theorem strictAntiOn_uniformSinkPath_entropy {D : ℕ} (hD : 2 ≤ D) :
    StrictAntiOn
      (fun s : ℝ ↦ if hs : 0 < s ∧ s < 1 then
        shannonEntropy (uniformSinkPath hD hs.1 hs.2).toClosedSimplex else 0)
      (Set.Ico (D : ℝ)⁻¹ 1) := by
  have hpos : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine (uniformSinkPath_strictAntiOn hD).congr fun s hs ↦ ?_
  have hcond : 0 < s ∧ s < 1 := ⟨lt_of_lt_of_le hpos hs.1, hs.2⟩
  split_ifs
  rw [uniformSinkPath_def, shannonEntropy_sinkEmbed_eq_checkpointEntropyFun hD]

/-- Unattained supremum of apparent entropy drop along `uniformSinkPath` is $\log D$
(`cor:checkpoint`). -/
theorem sSup_uniformSinkPath_collapse {D : ℕ} (hD : 2 ≤ D) :
    sSup { y : ℝ | ∃ (s : ℝ) (hs : s ∈ Set.Ioo (D : ℝ)⁻¹ 1),
      y = shannonEntropy (uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega)))).toClosedSimplex -
        shannonEntropy (uniformSinkPath hD
          (lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hs.1) hs.2).toClosedSimplex } =
      Real.log D ∧
    ∀ (s : ℝ) (hs : s ∈ Set.Ioo (D : ℝ)⁻¹ 1),
      shannonEntropy (uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega)))).toClosedSimplex -
        shannonEntropy (uniformSinkPath hD
          (lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hs.1) hs.2).toClosedSimplex <
        Real.log D := by
  let S : Set ℝ := { y : ℝ | ∃ (s : ℝ) (hs : s ∈ Set.Ioo (D : ℝ)⁻¹ 1),
    y = shannonEntropy (uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega)))).toClosedSimplex -
      shannonEntropy (uniformSinkPath hD
        (lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hs.1) hs.2).toClosedSimplex }
  have hlt_all : ∀ (s : ℝ) (hs : s ∈ Set.Ioo (D : ℝ)⁻¹ 1),
      shannonEntropy (uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega)))).toClosedSimplex -
        shannonEntropy (uniformSinkPath hD
          (lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hs.1) hs.2).toClosedSimplex <
        Real.log D := fun s hs ↦ by
    rw [shannonEntropy_uniformSinkPath_inv_dim hD]
    linarith [shannonEntropy_pos hD
      (uniformSinkPath hD (lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hs.1) hs.2)]
  have hDinv_lt : (D : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega))
  have hSne : S.Nonempty := ⟨_, ((D : ℝ)⁻¹ + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hBdd : BddAbove S := ⟨Real.log D, by rintro y ⟨s, hs, rfl⟩; exact (hlt_all s hs).le⟩
  refine ⟨le_antisymm (csSup_le hSne fun y ⟨s, hs, hy⟩ ↦ hy ▸ (hlt_all s hs).le) ?_, hlt_all⟩
  by_contra! hb
  have hmem : Set.Ioo (D : ℝ)⁻¹ 1 ∩
      (checkpointEntropyFun (uniformComp (D - 1) (by omega))) ⁻¹'
        Set.Iio (Real.log D - sSup S) ∈ 𝓝[<] (1 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsLT hDinv_lt)
      (tendsto_checkpointEntropyFun_uniformComp_nhdsLT_one hD (Iio_mem_nhds (sub_pos.mpr hb)))
  rcases Filter.nonempty_of_mem hmem with ⟨s, hs, hf_lt⟩
  have hyS : Real.log D - checkpointEntropyFun (uniformComp (D - 1) (by omega)) s ∈ S := by
    refine ⟨s, hs, ?_⟩
    rw [shannonEntropy_uniformSinkPath_inv_dim hD, uniformSinkPath_def,
      shannonEntropy_sinkEmbed_eq_checkpointEntropyFun hD]
  have hle := le_csSup hBdd hyS
  simp only [Set.mem_preimage, Set.mem_Iio] at hf_lt
  linarith

/-- For every $\varepsilon \in (0, \log D)$, there exists $s \in (1/2, 1)$ achieving an apparent
entropy collapse exceeding $\log D - \varepsilon$ while leaving both $p'$ and $\CAc \equiv 0$
unchanged (`cor:checkpoint`). -/
theorem exists_uniformSinkPath_collapse_gt {D : ℕ} (hD : 2 ≤ D) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.log D)) :
    ∃ (s : ℝ) (hs0 : 2⁻¹ < s) (hs1 : s < 1),
      let pInit := uniformSinkPath hD (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (show 1 < D by omega)))
      let pEnd := uniformSinkPath hD (lt_trans (by norm_num) hs0) hs1
      Real.log D - ε < shannonEntropy pInit.toClosedSimplex - shannonEntropy pEnd.toClosedSimplex ∧
        sinkDrop hD pEnd = sinkDrop hD pInit ∧
        CAc hD pEnd = 0 ∧ CAc hD pInit = 0 := by
  have hmem : Set.Ioo (2⁻¹ : ℝ) 1 ∩
      (checkpointEntropyFun (uniformComp (D - 1) (by omega))) ⁻¹' Set.Iio ε ∈ 𝓝[<] (1 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsLT (by norm_num))
      (tendsto_checkpointEntropyFun_uniformComp_nhdsLT_one hD (Iio_mem_nhds hε.1))
  rcases Filter.nonempty_of_mem hmem with ⟨s, hs, hf_lt⟩
  refine ⟨s, hs.1, hs.2, ?_, ?_, CAc_uniformSinkPath hD _ _, CAc_uniformSinkPath hD _ _⟩
  · rw [shannonEntropy_uniformSinkPath_inv_dim hD, uniformSinkPath_def,
      shannonEntropy_sinkEmbed_eq_checkpointEntropyFun hD]
    simp only [Set.mem_preimage, Set.mem_Iio] at hf_lt
    linarith
  · simp only [sinkDrop_uniformSinkPath]

/-! ### Dispersion versus majorization counterexample (`rem:schur`) -/

/-- Schur-convexity counterexample $p = (4/5, 199/1000, 1/1000)$ (`rem:schur`). -/
noncomputable def schurWitnessP : OpenSimplex 3 :=
  mkSimplex3 (4 / 5) (199 / 1000) (1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Schur-convexity counterexample $q = (39/50, 219/1000, 1/1000)$ (`rem:schur`). -/
noncomputable def schurWitnessQ : OpenSimplex 3 :=
  mkSimplex3 (39 / 50) (219 / 1000) (1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem schurWitnessP_zero : schurWitnessP.1 0 = 4 / 5 :=
  mkSimplex3_zero _ _ _ _ _ _ _
@[simp] theorem schurWitnessP_one : schurWitnessP.1 1 = 199 / 1000 :=
  mkSimplex3_one _ _ _ _ _ _ _
@[simp] theorem schurWitnessP_two : schurWitnessP.1 2 = 1 / 1000 :=
  mkSimplex3_two _ _ _ _ _ _ _

@[simp] theorem schurWitnessQ_zero : schurWitnessQ.1 0 = 39 / 50 :=
  mkSimplex3_zero _ _ _ _ _ _ _
@[simp] theorem schurWitnessQ_one : schurWitnessQ.1 1 = 219 / 1000 :=
  mkSimplex3_one _ _ _ _ _ _ _
@[simp] theorem schurWitnessQ_two : schurWitnessQ.1 2 = 1 / 1000 :=
  mkSimplex3_two _ _ _ _ _ _ _

/-- `schurWitnessP` majorizes `schurWitnessQ`: $q \prec p$ (`rem:schur`). -/
theorem schurWitnessQ_majorizedBy_schurWitnessP :
    TauCeti.MajorizedBy (fun i ↦ schurWitnessQ.1 i) (fun i ↦ schurWitnessP.1 i) := by
  have hp_anti : Antitone (fun i ↦ schurWitnessP.1 i) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hq_anti : Antitone (fun i ↦ schurWitnessQ.1 i) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff,
    TauCeti.decSort_eq_self_of_antitone hq_anti, TauCeti.decSort_eq_self_of_antitone hp_anti]
  refine ⟨fun k ↦ ?_, by rw [schurWitnessQ.sum_eq_one, schurWitnessP.sum_eq_one]⟩
  rcases k with _ | _ | _ | k
  · simp
  · simp [TauCeti.prefixSum_succ (by decide : 0 < 3)]; norm_num
  · simp [TauCeti.prefixSum_succ (by decide : 0 < 3), TauCeti.prefixSum_succ (by decide : 1 < 3)]
    norm_num
  · rw [TauCeti.prefixSum_of_le (by omega : 3 ≤ k + 3),
      TauCeti.prefixSum_of_le (by omega : 3 ≤ k + 3),
      schurWitnessQ.sum_eq_one, schurWitnessP.sum_eq_one]

/-- Shannon entropy respects the majorization order $H(p) < H(q)$ (`rem:schur`). -/
theorem shannonEntropy_schurWitnessP_lt_schurWitnessQ :
    shannonEntropy schurWitnessP.toClosedSimplex <
      shannonEntropy schurWitnessQ.toClosedSimplex := by
  have h1 := Real.strictConcaveOn_negMulLog.2
    (show (199 / 1000 : ℝ) ∈ Set.Ici 0 by norm_num) (show (4 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) < 20 / 601) (by norm_num : (0 : ℝ) < 581 / 601)
    (by norm_num)
  have h2 := Real.strictConcaveOn_negMulLog.2
    (show (199 / 1000 : ℝ) ∈ Set.Ici 0 by norm_num) (show (4 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) < 581 / 601) (by norm_num : (0 : ℝ) < 20 / 601)
    (by norm_num)
  have hcomb1 : (20 / 601 : ℝ) • (199 / 1000 : ℝ) + (581 / 601 : ℝ) • (4 / 5 : ℝ) = 39 / 50 := by
    norm_num [smul_eq_mul]
  have hcomb2 : (581 / 601 : ℝ) • (199 / 1000 : ℝ) + (20 / 601 : ℝ) • (4 / 5 : ℝ) =
      219 / 1000 := by
    norm_num [smul_eq_mul]
  rw [hcomb1] at h1; rw [hcomb2] at h2
  simp only [smul_eq_mul] at h1 h2
  rw [shannonEntropy_def, shannonEntropy_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [OpenSimplex.coe_toClosedSimplex, schurWitnessP_zero, schurWitnessP_one,
    schurWitnessP_two, schurWitnessQ_zero, schurWitnessQ_one, schurWitnessQ_two]
  linarith

private lemma clr_norm_sq_fin3 (u : OpenSimplex 3) :
    ‖(clr u).1‖ ^ 2 =
      ((Real.log (u.1 0) - Real.log (u.1 1)) ^ 2 +
       (Real.log (u.1 0) - Real.log (u.1 2)) ^ 2 +
       (Real.log (u.1 1) - Real.log (u.1 2)) ^ 2) / 3 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, clr_apply, clr_apply, clr_apply,
    Fin.sum_univ_three]
  norm_num; ring

private lemma log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h; linarith

/-- Despite $q \prec p$ and $H(p) < H(q)$, the CLR norm is strictly smaller at $p$:
$\|\clr(p)\|_2 < \|\clr(q)\|_2$ (`rem:schur`). -/
theorem norm_clr_schurWitnessP_lt_schurWitnessQ :
    ‖(clr schurWitnessP).1‖ < ‖(clr schurWitnessQ).1‖ := by
  let a := Real.log (800 : ℝ)
  let a' := Real.log (780 : ℝ)
  let b := Real.log (199 : ℝ)
  let b' := Real.log (219 : ℝ)
  let δa := Real.log (40 / 39 : ℝ)
  let δb := Real.log (219 / 199 : ℝ)
  have hp_sq : (3 / 2 : ℝ) * ‖(clr schurWitnessP).1‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
    rw [clr_norm_sq_fin3, schurWitnessP_zero, schurWitnessP_one, schurWitnessP_two]
    have ha : Real.log (4 / 5 : ℝ) - Real.log (1 / 1000 : ℝ) = a := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num [a]
    have hb : Real.log (199 / 1000 : ℝ) - Real.log (1 / 1000 : ℝ) = b := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num [b]
    have hab : Real.log (4 / 5 : ℝ) - Real.log (199 / 1000 : ℝ) = a - b := by linarith
    rw [ha, hb, hab]; ring
  have hq_sq : (3 / 2 : ℝ) * ‖(clr schurWitnessQ).1‖ ^ 2 = a' ^ 2 - a' * b' + b' ^ 2 := by
    rw [clr_norm_sq_fin3, schurWitnessQ_zero, schurWitnessQ_one, schurWitnessQ_two]
    have ha' : Real.log (39 / 50 : ℝ) - Real.log (1 / 1000 : ℝ) = a' := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num [a']
    have hb' : Real.log (219 / 1000 : ℝ) - Real.log (1 / 1000 : ℝ) = b' := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num [b']
    have hab' : Real.log (39 / 50 : ℝ) - Real.log (219 / 1000 : ℝ) = a' - b' := by linarith
    rw [ha', hb', hab']; ring
  have hδa_eq : a - a' = δa := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num [δa]
  have hδb_eq : b' - b = δb := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
  have hdiff : (3 / 2 : ℝ) * (‖(clr schurWitnessQ).1‖ ^ 2 - ‖(clr schurWitnessP).1‖ ^ 2) =
      δb * (b + b' - a) - δa * (a + a' - b') := by
    rw [mul_sub, hq_sq, hp_sq, ← hδa_eq, ← hδb_eq]; ring
  have hδb_lo : (20 / 219 : ℝ) ≤ δb := by
    have h := log_ge_one_sub_inv (by norm_num : (0 : ℝ) < 219 / 199)
    norm_num at h; exact h
  have hδa_hi : δa ≤ 1 / 39 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40 / 39)
    norm_num at h; exact h
  have hδa_pos : 0 < δa := Real.log_pos (by norm_num)
  have hlow_sum : 5 * Real.log 2 < b + b' - a := by
    have hcomb : b + b' - a = Real.log (199 * 219 / 800 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log (199 * 219 / 800 : ℝ) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at hpow; rwa [hcomb]
  have hcomb_hi : a + a' - b' = Real.log (800 * 780 / 219 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hhi_sum : a + a' - b' < 12 * Real.log 2 := by
    have hpow : Real.log (800 * 780 / 219 : ℝ) < Real.log ((2 : ℝ) ^ 12) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at hpow; rwa [hcomb_hi]
  have hsum_pos : 0 < a + a' - b' := hcomb_hi ▸ Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod1 : (20 / 219 : ℝ) * (5 * Real.log 2) < δb * (b + b' - a) := by nlinarith
  have hprod2 : δa * (a + a' - b') < (1 / 39 : ℝ) * (12 * Real.log 2) := by nlinarith
  have hsq_lt : ‖(clr schurWitnessP).1‖ ^ 2 < ‖(clr schurWitnessQ).1‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (clr schurWitnessP).1, norm_nonneg (clr schurWitnessQ).1]

/-- Content-channel $D = 4$ counterpart of `rem:schur`: embedding `schurWitnessP` and
`schurWitnessQ` as content compositions with sink mass $s \in (0, 1)$ gives $\widetilde{q}' \prec
\widetilde{p}'$, $H(\widetilde{p}') < H(\widetilde{q}')$, and $H(\widetilde{p}) <
H(\widetilde{q})$, while $\CAc(\widetilde{p}) < \CAc(\widetilde{q})$. -/
theorem schur_content_channel_counterexample {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let pTilde : OpenSimplex 4 := sinkEmbed (by omega) hs0 hs1 schurWitnessP
    let qTilde : OpenSimplex 4 := sinkEmbed (by omega) hs0 hs1 schurWitnessQ
    TauCeti.MajorizedBy (fun i ↦ (sinkDrop (by omega) qTilde).1 i)
        (fun i ↦ (sinkDrop (by omega) pTilde).1 i) ∧
      shannonEntropy (sinkDrop (by omega) pTilde).toClosedSimplex <
        shannonEntropy (sinkDrop (by omega) qTilde).toClosedSimplex ∧
      shannonEntropy pTilde.toClosedSimplex < shannonEntropy qTilde.toClosedSimplex ∧
      CAc (by omega) pTilde < CAc (by omega) qTilde := by
  dsimp only
  rw [sinkDrop_sinkEmbed, sinkDrop_sinkEmbed, CAc_sinkEmbed, CAc_sinkEmbed,
    shannonEntropy_sinkEmbed, shannonEntropy_sinkEmbed]
  refine ⟨schurWitnessQ_majorizedBy_schurWitnessP,
    shannonEntropy_schurWitnessP_lt_schurWitnessQ, ?_,
    norm_clr_schurWitnessP_lt_schurWitnessQ⟩
  nlinarith [sub_pos.mpr hs1, shannonEntropy_schurWitnessP_lt_schurWitnessQ]

end Papers.arxiv_2608_14712

end
