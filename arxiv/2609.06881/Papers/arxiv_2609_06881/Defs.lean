module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized SED Routing, Boundary Separation, and Quadratic Lyapunov Drift

Core definitions and lemmas for two-server heterogeneous load balancing under parameterized
Shortest Expected Delay ($\mathrm{SED}(r)$) policies from `arXiv:2609.06881v1`, verified under
standard Lean axioms.

## Main declarations

`Server`, `QueueState`, `rStar`, `sedDelay`, `sedOptimalSet`, `sedDecision`, `uValCandidates`,
`uVal`, `lem_sed_agrees`, `lem_number_approximation`, `sedRateKernel`, `sedGenerator`,
`sedJumpRate`, `lyapunovPhi`, `deltaOne`, `deltaTwo`, `deltaMin`, `driftConstA`, `driftConstB`,
`kappaBound`, `compactSetC`, `overflowSetM`, `boundarySetB`, `thetaExp`, `emptyProbP`,
`boundaryXi`, `hitStepEll`, `betaBound`, `gammaBound`, `lem_lyap_subgeom_drift`,
`sedGenerator_sqrt_lyapunovPhi_le`.

## Source correspondence

* `\label{eq:SEDr_dec}`–`\label{lem:SED_agrees}` (`ModelDescription.tex`): `sedDelay`,
  `sedOptimalSet`, `sedDecision`, `sedDecision_notMem_sedOptimalSet_iff`, `uVal`, `lem_sed_agrees`.
* `\label{lem:number_approximation}` (`ProofOutline.tex`): `lem_number_approximation`.
* `\label{eq:def_drift_operator}`–`\label{eq:bnd_B_squared_final}`,
  `\label{lem:lyap_subgeom_drift}` (`SEDPolicy.tex`, `Appendix.tex`): `sedRateKernel` through
  `gammaBound`, `lem_lyap_subgeom_drift`, `sedGenerator_sqrt_lyapunovPhi_le`.

## Formalization Notes

* `\eqref{eq:disagree_ql_ratio}` omits $(q_2+1)/(q_1+1) = \hat{r} < r$ under server-1 tie breaking;
  `sedDecision_notMem_sedOptimalSet_iff` includes this disjunct, and Lemma 1 holds unchanged.
* `\eqref{eq:def_u_M}` has an empty candidate set at $(m, r) = (0, 1)$; setting `uVal 1 0 := 1`
  preserves positivity, antitonicity, convergence to $0$, and Lemma 1.
-/

@[expose] public section

namespace Papers.arxiv_2609_06881

open Filter Finset Set Topology

/-- Identifier of the two heterogeneous servers in the parallel queueing system. -/
inductive Server : Type | one | two deriving DecidableEq, Repr
/-- Finite enumeration of the two servers. -/
instance instFintypeServer : Fintype Server where
  elems := {Server.one, Server.two}
  complete i := by cases i <;> simp
/-- Queue-length vector $(q_1, q_2) \in \mathbb{N}^2$ recording total customers at each server. -/
abbrev QueueState : Type := ℕ × ℕ
/-- True service-rate ratio $r^* = \mu_2 / \mu_1$ governing Shortest Expected Delay routing. -/
noncomputable def rStar (μ₁ μ₂ : ℝ) : ℝ := μ₂ / μ₁
lemma rStar_def (μ₁ μ₂ : ℝ) : rStar μ₁ μ₂ = μ₂ / μ₁ := rfl
@[simp, grind =] lemma rStar_apply (μ₁ μ₂ : ℝ) : rStar μ₁ μ₂ = μ₂ / μ₁ := rfl
lemma rStar_pos {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) : 0 < rStar μ₁ μ₂ := div_pos hμ₂ hμ₁

/-- Scaled expected-delay proxy at state $q = (q_1, q_2)$ under parameter $r$. -/
def sedDelay (r : ℝ) (q : ℕ × ℕ) : Server → ℝ
  | Server.one => r * ((q.1 : ℝ) + 1)
  | Server.two => (q.2 : ℝ) + 1
@[simp, grind =] lemma sedDelay_one (r : ℝ) (q : ℕ × ℕ) :
    sedDelay r q Server.one = r * ((q.1 : ℝ) + 1) := rfl
@[simp, grind =] lemma sedDelay_two (r : ℝ) (q : ℕ × ℕ) :
    sedDelay r q Server.two = (q.2 : ℝ) + 1 := rfl

/-- Set $\mathcal{D}_{\mathrm{SED}(r)}(q)$ of servers minimizing `sedDelay r q`. -/
def sedOptimalSet (r : ℝ) (q : ℕ × ℕ) : Set Server := {i | ∀ j, sedDelay r q i ≤ sedDelay r q j}
@[simp, grind =] lemma one_mem_sedOptimalSet_iff (r : ℝ) (q : ℕ × ℕ) :
    Server.one ∈ sedOptimalSet r q ↔ r ≤ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) := by
  rw [sedOptimalSet, Set.mem_ofPred_eq, le_div_iff₀ (by positivity)]
  exact ⟨fun h ↦ h Server.two, fun h j ↦ by cases j <;> simp [h]⟩
@[simp, grind =] lemma two_mem_sedOptimalSet_iff (r : ℝ) (q : ℕ × ℕ) :
    Server.two ∈ sedOptimalSet r q ↔ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) ≤ r := by
  rw [sedOptimalSet, Set.mem_ofPred_eq, div_le_iff₀ (by positivity)]
  exact ⟨fun h ↦ h Server.one, fun h j ↦ by cases j <;> simp [h]⟩

/-- Deterministic $\mathrm{SED}(r)$ routing decision breaking ties in favor of server 1. -/
noncomputable def sedDecision (r : ℝ) (q : ℕ × ℕ) : Server :=
  if r ≤ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) then Server.one else Server.two
lemma sedDecision_def (r : ℝ) (q : ℕ × ℕ) : sedDecision r q =
    if r ≤ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) then Server.one else Server.two := rfl
@[simp, grind =] lemma sedDecision_eq_one_iff (r : ℝ) (q : ℕ × ℕ) :
    sedDecision r q = Server.one ↔ r ≤ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) := by
  rw [sedDecision_def]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma sedDecision_eq_two_iff (r : ℝ) (q : ℕ × ℕ) :
    sedDecision r q = Server.two ↔ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) < r := by
  rw [sedDecision_def]; split_ifs with h <;> [simp [not_lt.mpr h]; simp [not_le.mp h]]
lemma sedDecision_mem_sedOptimalSet_self (r : ℝ) (q : ℕ × ℕ) :
    sedDecision r q ∈ sedOptimalSet r q := by
  rw [sedDecision_def]; split_ifs with h
  · exact (one_mem_sedOptimalSet_iff r q).mpr h
  · exact (two_mem_sedOptimalSet_iff r q).mpr (le_of_not_ge h)

/-- Exact characterization of states where $\mathrm{SED}(\hat{r})$ disagrees with
$\mathcal{D}_{\mathrm{SED}(r)}(q)$ under server-1 tie breaking. -/
theorem sedDecision_notMem_sedOptimalSet_iff (r rHat : ℝ) (q : ℕ × ℕ) :
    sedDecision rHat q ∉ sedOptimalSet r q ↔
      (((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - r) * (((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - rHat) < 0 ∨
        (((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) = rHat ∧ rHat < r) := by
  set x : ℝ := ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1); rw [sedDecision_def]; split_ifs with hHat
  · rw [one_mem_sedOptimalSet_iff, not_le]; refine ⟨fun hr ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hHat with rfl | hlt
      · exact Or.inr ⟨rfl, hr⟩
      · exact Or.inl (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · rintro (hmul | ⟨rfl, hr⟩) <;> [nlinarith; exact hr]
  · rw [two_mem_sedOptimalSet_iff, not_le]; have hlt : x < rHat := not_le.mp hHat
    refine ⟨fun hr ↦ Or.inl (mul_neg_of_pos_of_neg (by linarith) (by linarith)), ?_⟩
    rintro (hmul | ⟨heq, -⟩) <;> [nlinarith; linarith]

lemma sedDecision_notMem_imp_abs_sub_le {r rHat : ℝ} {q : ℕ × ℕ}
    (hdis : sedDecision rHat q ∉ sedOptimalSet r q) :
    |((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - r| ≤ |r - rHat| ∧ (q.2 : ℝ) + 1 ≠ r * ((q.1 : ℝ) + 1) := by
  have hq₁ : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
  have hne_of (v : ℝ) (hv : v = ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1)) (hne : v ≠ r) :
      (q.2 : ℝ) + 1 ≠ r * ((q.1 : ℝ) + 1) := by rwa [hv, ne_eq, div_eq_iff hq₁.ne'] at hne
  rcases (sedDecision_notMem_sedOptimalSet_iff r rHat q).mp hdis with hmul | ⟨hx, hlt⟩
  · rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [abs_of_pos h1, abs_of_neg (by linarith)]; linarith, hne_of _ rfl (by linarith)⟩
    · exact ⟨by rw [abs_of_neg h1, abs_of_pos (by linarith)]; linarith, hne_of _ rfl (by linarith)⟩
  · exact ⟨by rw [hx, abs_sub_comm], hne_of _ hx.symm hlt.ne⟩

/-- Admissible states in $\{0,\dots,m\}^2$ not lying on the tie boundary $q_2 + 1 = r(q_1 + 1)$. -/
noncomputable def uValCandidates (r : ℝ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic m ×ˢ Finset.Iic m).filter (fun q ↦ ((q.2 : ℝ) + 1) ≠ r * ((q.1 : ℝ) + 1))
@[simp, grind =] lemma mem_uValCandidates_iff {r : ℝ} {m : ℕ} {q : ℕ × ℕ} :
    q ∈ uValCandidates r m ↔ q.1 ≤ m ∧ q.2 ≤ m ∧ ((q.2 : ℝ) + 1) ≠ r * ((q.1 : ℝ) + 1) := by
  simp [uValCandidates, and_assoc]
lemma uValCandidates_nonempty_of_ne_one {r : ℝ} (hr : r ≠ 1) (m : ℕ) :
    (uValCandidates r m).Nonempty :=
  ⟨(0, 0), mem_uValCandidates_iff.mpr ⟨Nat.zero_le m, Nat.zero_le m, by simpa [eq_comm] using hr⟩⟩
lemma uValCandidates_nonempty_of_pos (r : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (uValCandidates r m).Nonempty :=
  if hr : r = 1 then ⟨(0, 1), mem_uValCandidates_iff.mpr ⟨Nat.zero_le m, hm, by subst hr; norm_num⟩⟩
  else uValCandidates_nonempty_of_ne_one hr m

/-- Minimal separation $u_r(m)$ between $r$ and non-boundary ratios $(q_2 + 1)/(q_1 + 1)$ on
$\{0,\dots,m\}^2$ (valued $1$ at $(m, r) = (0, 1)$). -/
noncomputable def uVal (r : ℝ) (m : ℕ) : ℝ :=
  if h : (uValCandidates r m).Nonempty then
    (uValCandidates r m).inf' h (fun q ↦ |((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - r|) else 1
lemma uVal_eq_inf' {r : ℝ} {m : ℕ} (h : (uValCandidates r m).Nonempty) :
    uVal r m = (uValCandidates r m).inf' h (fun q ↦ |((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - r|) := by
  rw [uVal]; split_ifs; rfl
lemma uVal_pos (r : ℝ) (m : ℕ) : 0 < uVal r m := by
  rw [uVal]; split_ifs with h
  · rw [Finset.lt_inf'_iff]; intro q hq; have hq₁ : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
    have hne := (mem_uValCandidates_iff.mp hq).2.2
    exact abs_pos.mpr (sub_ne_zero.mpr <| by rwa [ne_eq, div_eq_iff hq₁.ne'])
  · norm_num
lemma uVal_le_abs_sub {r : ℝ} {m : ℕ} {q : ℕ × ℕ} (hq₁ : q.1 ≤ m) (hq₂ : q.2 ≤ m)
    (hne : ((q.2 : ℝ) + 1) ≠ r * ((q.1 : ℝ) + 1)) :
    uVal r m ≤ |((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - r| := by
  have hmem : q ∈ uValCandidates r m := mem_uValCandidates_iff.mpr ⟨hq₁, hq₂, hne⟩
  rw [uVal_eq_inf' ⟨q, hmem⟩]; exact Finset.inf'_le _ hmem
lemma uVal_antitone (r : ℝ) : Antitone (uVal r) := fun m₁ m₂ hm ↦ by
  have hsub : uValCandidates r m₁ ⊆ uValCandidates r m₂ := fun q hq ↦ by
    rcases mem_uValCandidates_iff.mp hq with ⟨hq1, hq2, hne⟩
    exact mem_uValCandidates_iff.mpr ⟨hq1.trans hm, hq2.trans hm, hne⟩
  by_cases h₁ : (uValCandidates r m₁).Nonempty
  · rw [uVal_eq_inf' h₁, uVal_eq_inf' (h₁.mono hsub)]
    exact Finset.le_inf' _ _ fun q hq ↦ Finset.inf'_le _ (hsub hq)
  · obtain rfl : r = 1 := by_contra fun hr ↦ h₁ (uValCandidates_nonempty_of_ne_one hr m₁)
    obtain rfl : m₁ = 0 := by_contra fun hm₁ ↦
      h₁ (uValCandidates_nonempty_of_pos 1 (Nat.one_le_iff_ne_zero.mpr hm₁))
    rcases eq_or_ne m₂ 0 with rfl | hm₂; · exact le_rfl
    have h0 : uVal 1 0 = 1 := by rw [uVal]; split_ifs; rfl
    linarith [uVal_le_abs_sub (r := 1) (q := (0, 1)) (Nat.zero_le m₂)
      (Nat.one_le_iff_ne_zero.mpr hm₂) (by norm_num),
      show |(((1 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 1) - 1| = 1 by norm_num]

/-- For every $r > 0$, `uVal r m` converges to $0$ as $m \to \infty$. -/
theorem tendsto_uVal_atTop {r : ℝ} (hr : 0 < r) : Tendsto (uVal r) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let N : ℕ := max ⌈2 / ε⌉₊ ⌈1 / r⌉₊ + 1; have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrN : 1 ≤ r * ((N : ℝ) + 1) := by
    have hlt : 1 / r < (N : ℝ) := (Nat.le_ceil _).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le (le_max_right ⌈2 / ε⌉₊ ⌈1 / r⌉₊))
    rw [div_lt_iff₀ hr] at hlt; linarith
  have hεN : 1 / ((N : ℝ) + 1) < ε := by
    have hlt : 2 / ε < (N : ℝ) + 1 := (Nat.le_ceil _).trans_lt (by
      have hle : (⌈2 / ε⌉₊ : ℝ) ≤ max ⌈2 / ε⌉₊ ⌈1 / r⌉₊ := by exact_mod_cast le_max_left _ _
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith)
    rw [div_lt_iff₀ hε] at hlt; rw [div_lt_iff₀ hN_pos]; linarith
  let k : ℕ := ⌊r * ((N : ℝ) + 1) - 1⌋₊; let m₀ : ℕ := max N (k + 1)
  have hk_le : (k : ℝ) + 1 ≤ r * ((N : ℝ) + 1) := by linarith [Nat.floor_le (sub_nonneg.mpr hrN)]
  have hk_lt : r * ((N : ℝ) + 1) < (k : ℝ) + 2 := by
    linarith [Nat.lt_floor_add_one (r * ((N : ℝ) + 1) - 1)]
  have hm₀_lt : uVal r m₀ < ε := by
    by_cases heq : ((k : ℝ) + 1) = r * ((N : ℝ) + 1)
    · have hle := uVal_le_abs_sub (r := r) (m := m₀) (q := (N, k + 1))
        (le_max_left _ _) (le_max_right _ _) (by push_cast; linarith)
      rw [show (((k + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) - r = 1 / ((N : ℝ) + 1) by
        field_simp; push_cast; linarith, abs_of_pos (by positivity)] at hle; linarith
    · have hle := uVal_le_abs_sub (r := r) (m := m₀) (q := (N, k))
        (le_max_left _ _) ((Nat.le_succ k).trans (le_max_right _ _)) heq
      rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hN_pos).mpr hk_le)),
        show -(((k : ℝ) + 1) / ((N : ℝ) + 1) - r) =
          (r * ((N : ℝ) + 1) - ((k : ℝ) + 1)) / ((N : ℝ) + 1) by field_simp; ring] at hle
      linarith [(div_lt_div_iff_of_pos_right hN_pos).mpr
        (by linarith : r * ((N : ℝ) + 1) - ((k : ℝ) + 1) < 1)]
  refine ⟨m₀, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (uVal_pos r m)]; exact (uVal_antitone r hm).trans_lt hm₀_lt

/-- Agreement of $\mathrm{SED}(\hat{r})$ with $\mathcal{D}_{\mathrm{SED}(r)}(q)$ on
$\{0,\dots,m\}^2$ whenever $|r - \hat{r}| < u_r(m)$. -/
theorem lem_sed_agrees {r rHat : ℝ} {m : ℕ} (hr : 0 < r) (hrHat : 0 < rHat)
    (hdist : |r - rHat| < uVal r m) {q : ℕ × ℕ} (hq₁ : q.1 ≤ m) (hq₂ : q.2 ≤ m) :
    sedDecision rHat q ∈ sedOptimalSet r q := by
  by_contra hnot; rcases sedDecision_notMem_imp_abs_sub_le hnot with ⟨-, hne⟩
  have hq1_pos : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
  rw [sedDecision_def] at hnot; split_ifs at hnot with hHat
  · have hnot' := not_le.mp (mt (one_mem_sedOptimalSet_iff r q).mpr hnot)
    have hd := ((div_lt_iff₀' hr).mpr ((div_lt_iff₀ hq1_pos).mp hnot')).trans_le
      ((le_div_iff₀' hrHat).mpr ((le_div_iff₀ hq1_pos).mp hHat))
    rw [abs_of_pos (sub_pos.mpr (by linarith))] at hdist
    linarith [uVal_le_abs_sub hq₁ hq₂ hne, abs_of_neg (sub_neg.mpr hnot')]
  · have hnot' := not_le.mp (mt (two_mem_sedOptimalSet_iff r q).mpr hnot)
    have hd := ((div_lt_iff₀' hrHat).mpr ((div_lt_iff₀ hq1_pos).mp (not_le.mp hHat))).trans
      ((lt_div_iff₀' hr).mpr ((lt_div_iff₀ hq1_pos).mp hnot'))
    rw [abs_of_neg (sub_neg.mpr (by linarith [not_le.mp hHat]))] at hdist
    linarith [uVal_le_abs_sub hq₁ hq₂ hne, abs_of_pos (sub_pos.mpr hnot')]

private lemma uVal_rat_ge {r : ℚ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    1 / (((m : ℝ) + 1) * (r.den : ℝ)) ≤ uVal (r : ℝ) m := by
  rw [uVal_eq_inf' (uValCandidates_nonempty_of_pos (r : ℝ) hm), Finset.le_inf'_iff]
  intro q hq; rcases mem_uValCandidates_iff.mp hq with ⟨hq₁, -, hne⟩
  have hq1_pos : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  have hnum : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast Rat.num_pos.mpr hr)]
  let k₁ : ℕ := (q.2 + 1) * r.den; let k₂ : ℕ := r.num.natAbs * (q.1 + 1)
  have hk_ne : k₁ ≠ k₂ := fun heq ↦ hne <| by
    rw [hr_eq]; field_simp; have hR : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast heq
    simp only [k₁, k₂, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hnum] at hR; linarith
  have hint : (1 : ℝ) ≤ |((q.2 : ℝ) + 1) * (r.den : ℝ) - ((q.1 : ℝ) + 1) * (r.num : ℝ)| := by
    rw [show ((q.2 : ℝ) + 1) * (r.den : ℝ) - ((q.1 : ℝ) + 1) * (r.num : ℝ) = (k₁ : ℝ) - k₂ by
      simp only [k₁, k₂, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hnum]; ring]
    rcases Nat.lt_or_gt_of_ne hk_ne with h | h
    · rw [abs_of_nonpos (by linarith [show (k₁ : ℝ) + 1 ≤ k₂ by exact_mod_cast h])]
      linarith [show (k₁ : ℝ) + 1 ≤ k₂ by exact_mod_cast h]
    · rw [abs_of_nonneg (by linarith [show (k₂ : ℝ) + 1 ≤ k₁ by exact_mod_cast h])]
      linarith [show (k₂ : ℝ) + 1 ≤ k₁ by exact_mod_cast h]
  rw [hr_eq, div_sub_div _ _ hq1_pos.ne' hden_pos.ne', abs_div,
    abs_of_pos (mul_pos hq1_pos hden_pos)]
  exact (one_div_le_one_div_of_le (mul_pos hq1_pos hden_pos) (mul_le_mul_of_nonneg_right
    (by linarith [show (q.1 : ℝ) ≤ m by exact_mod_cast hq₁]) hden_pos.le)).trans
    (div_le_div_of_nonneg_right hint (mul_pos hq1_pos hden_pos).le)

/-- Rational lower bound $u_{a/b}(m) \ge 1 / ((m + 1) b)$ for coprime $a, b \ge 1$ and $m \ge 1$. -/
theorem lem_number_approximation {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hm : 1 ≤ m) :
    1 / (((m : ℝ) + 1) * (b : ℝ)) ≤ uVal ((a : ℝ) / (b : ℝ)) m := by
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hden : r.den = b := by
    have hg : Int.gcd (b : ℤ) (a : ℤ) = 1 := by
      simpa [Int.gcd_natCast_natCast] using hcop.symm.gcd_eq_one
    rw [show r = Rat.divInt (a : ℤ) (b : ℤ) by simp [r, Rat.divInt_eq_div], Rat.den_divInt]
    simp [Nat.ne_of_gt hb, hg]
  simpa [r, hden] using uVal_rat_ge hr_pos hm

/-- Off-diagonal transition rates of the birth-death process $Q_r^{\mathrm{SED}}$. -/
noncomputable def sedRateKernel (lam μ₁ μ₂ r : ℝ) (q q' : ℕ × ℕ) : ℝ :=
  if r ≤ ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) ∧ q' = (q.1 + 1, q.2) then lam
  else if ((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) < r ∧ q' = (q.1, q.2 + 1) then lam
  else if 0 < q.1 ∧ q' = (q.1 - 1, q.2) then μ₁
  else if 0 < q.2 ∧ q' = (q.1, q.2 - 1) then μ₂ else 0
/-- Infinitesimal generator $(\mathcal{L}_r \psi)(q)$ of $Q_r^{\mathrm{SED}}$. -/
noncomputable def sedGenerator (lam μ₁ μ₂ r : ℝ) (ψ : ℕ × ℕ → ℝ) (q : ℕ × ℕ) : ℝ :=
  (if r * ((q.1 : ℝ) + 1) ≤ (q.2 : ℝ) + 1 then lam * (ψ (q.1 + 1, q.2) - ψ q) else 0) +
  (if (q.2 : ℝ) + 1 < r * ((q.1 : ℝ) + 1) then lam * (ψ (q.1, q.2 + 1) - ψ q) else 0) +
  (if 0 < q.1 then μ₁ * (ψ (q.1 - 1, q.2) - ψ q) else 0) +
  (if 0 < q.2 then μ₂ * (ψ (q.1, q.2 - 1) - ψ q) else 0)
/-- Total outgoing jump rate $\nu_r(q) = \lambda + \mu_1 \mathbf{1}_{q_1 > 0} +
\mu_2 \mathbf{1}_{q_2 > 0}$. -/
noncomputable def sedJumpRate (lam μ₁ μ₂ : ℝ) (q : ℕ × ℕ) : ℝ :=
  lam + (if 0 < q.1 then μ₁ else 0) + (if 0 < q.2 then μ₂ else 0)

section Section4

variable {lam μ₁ μ₂ r : ℝ}

@[simp, grind =] lemma sedRateKernel_diag (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    sedRateKernel lam μ₁ μ₂ r q q = 0 := by
  rcases q with ⟨q₁, q₂⟩; simp only [sedRateKernel, Prod.mk.injEq]
  split_ifs <;> first | omega | rfl
lemma sedRateKernel_nonneg (hlam : 0 ≤ lam) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (r : ℝ) (q q' : ℕ × ℕ) :
    0 ≤ sedRateKernel lam μ₁ μ₂ r q q' := by simp only [sedRateKernel]; split_ifs <;> linarith
lemma stepDist_le_one_of_sedRateKernel_ne_zero {q q' : ℕ × ℕ}
    (hne : sedRateKernel lam μ₁ μ₂ r q q' ≠ 0) :
    Int.natAbs ((q.1 : ℤ) - q'.1) + Int.natAbs ((q.2 : ℤ) - q'.2) ≤ 1 := by
  rcases q with ⟨q₁, q₂⟩; rcases q' with ⟨q₁', q₂'⟩
  simp only [sedRateKernel, Prod.mk.injEq] at hne ⊢
  split_ifs at hne <;> first | omega | exact absurd rfl hne

private lemma hasSum_sedRateKernel_mul (lam μ₁ μ₂ r : ℝ) (f : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    HasSum (fun q' ↦ sedRateKernel lam μ₁ μ₂ r q q' * f q')
      ((if r * ((q.1 : ℝ) + 1) ≤ (q.2 : ℝ) + 1 then lam * f (q.1 + 1, q.2) else 0) +
       (if (q.2 : ℝ) + 1 < r * ((q.1 : ℝ) + 1) then lam * f (q.1, q.2 + 1) else 0) +
       (if 0 < q.1 then μ₁ * f (q.1 - 1, q.2) else 0) +
       (if 0 < q.2 then μ₂ * f (q.1, q.2 - 1) else 0)) := by
  have hq₁ : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
  refine ((((hasSum_ite_eq (q.1 + 1, q.2) _).add (hasSum_ite_eq (q.1, q.2 + 1) _)).add
    (hasSum_ite_eq (q.1 - 1, q.2) _)).add (hasSum_ite_eq (q.1, q.2 - 1) _)).congr_fun fun q' ↦ ?_
  rcases q with ⟨a, b⟩; dsimp only; simp only [sedRateKernel, le_div_iff₀ hq₁, div_lt_iff₀ hq₁]
  have ne12 : (a + 1, b) ≠ (a, b + 1) := by simp
  have ne13 : (a + 1, b) ≠ (a - 1, b) := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega
  have ne14 : (a + 1, b) ≠ (a, b - 1) := by simp
  have ne23 : (a, b + 1) ≠ (a - 1, b) := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega
  have ne24 : (a, b + 1) ≠ (a, b - 1) := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega
  rcases eq_or_ne q' (a + 1, b) with rfl | h1
  · simp only [↓reduceIte, and_true, ne12, ne13, ne14, and_false, add_zero]; split_ifs <;> ring
  · rcases eq_or_ne q' (a, b + 1) with rfl | h2
    · simp only [h1, ↓reduceIte, and_false, and_true, ne23, ne24, zero_add, add_zero]
      by_cases hr : r * ((a : ℝ) + 1) ≤ (b : ℝ) + 1 <;> [simp [not_lt.mpr hr]; simp [not_le.mp hr]]
    · by_cases h3 : 0 < a ∧ q' = (a - 1, b)
      · rcases h3 with ⟨ha, rfl⟩
        have ne34 : (a - 1, b) ≠ (a, b - 1) := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega
        simp [h1, h2, ha, ne34]
      · by_cases h4 : 0 < b ∧ q' = (a, b - 1)
        · rcases h4 with ⟨hb, rfl⟩
          have ne43 : (a, b - 1) ≠ (a - 1, b) := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega
          simp [h1, h2, hb, ne43]
        · have z3 : (if q' = (a - 1, b) then if 0 < a then μ₁ * f (a - 1, b) else 0 else 0) = 0 :=
            by split_ifs with heq ha <;> [exact absurd ⟨ha, heq⟩ h3; rfl; rfl]
          have z4 : (if q' = (a, b - 1) then if 0 < b then μ₂ * f (a, b - 1) else 0 else 0) = 0 :=
            by split_ifs with heq hb <;> [exact absurd ⟨hb, heq⟩ h4; rfl; rfl]
          rw [z3, z4]; simp [h1, h2, h3, h4]

lemma summable_sedRateKernel_mul (lam μ₁ μ₂ r : ℝ) (f : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    Summable (fun q' ↦ sedRateKernel lam μ₁ μ₂ r q q' * f q') :=
  (hasSum_sedRateKernel_mul lam μ₁ μ₂ r f q).summable
lemma summable_sedRateKernel (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    Summable (sedRateKernel lam μ₁ μ₂ r q) := by
  simpa using summable_sedRateKernel_mul lam μ₁ μ₂ r (fun _ ↦ 1) q
lemma le_sedJumpRate (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (q : ℕ × ℕ) : lam ≤ sedJumpRate lam μ₁ μ₂ q := by
  simp only [sedJumpRate]; split_ifs <;> linarith
lemma sedJumpRate_le (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (q : ℕ × ℕ) :
    sedJumpRate lam μ₁ μ₂ q ≤ lam + μ₁ + μ₂ := by simp only [sedJumpRate]; split_ifs <;> linarith
/-- The off-diagonal rates out of $q$ sum to the total jump rate `sedJumpRate`. -/
theorem tsum_sedRateKernel (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    (∑' q', sedRateKernel lam μ₁ μ₂ r q q') = sedJumpRate lam μ₁ μ₂ q := by
  have h := (hasSum_sedRateKernel_mul lam μ₁ μ₂ r (fun _ ↦ 1) q).tsum_eq
  simp only [mul_one] at h; rw [h, sedJumpRate]
  by_cases hr : r * ((q.1 : ℝ) + 1) ≤ (q.2 : ℝ) + 1 <;>
    [simp [hr, not_lt.mpr hr]; simp [hr, not_le.mp hr]]
/-- Series representation of `sedGenerator` against `sedRateKernel`. -/
theorem sedGenerator_eq_tsum (lam μ₁ μ₂ r : ℝ) (ψ : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    sedGenerator lam μ₁ μ₂ r ψ q = ∑' q', sedRateKernel lam μ₁ μ₂ r q q' * (ψ q' - ψ q) := by
  simpa [sedGenerator] using
    (hasSum_sedRateKernel_mul lam μ₁ μ₂ r (fun q' ↦ ψ q' - ψ q) q).tsum_eq.symm

/-- Quadratic Lyapunov function $\phi_r(q_1, q_2) = r q_1(q_1+1)/2 + q_2(q_2+1)/2$. -/
noncomputable def lyapunovPhi (r : ℝ) (q : ℕ × ℕ) : ℝ :=
  r * ((q.1 : ℝ) * ((q.1 : ℝ) + 1) / 2) + (q.2 : ℝ) * ((q.2 : ℝ) + 1) / 2
@[simp, grind =] lemma lyapunovPhi_zero (r : ℝ) : lyapunovPhi r (0, 0) = 0 := by simp [lyapunovPhi]
lemma lyapunovPhi_nonneg (hr : 0 ≤ r) (q : ℕ × ℕ) : 0 ≤ lyapunovPhi r q := by
  simp only [lyapunovPhi]; positivity
lemma lyapunovPhi_pos_of_ne_zero (hr : 0 < r) {q : ℕ × ℕ} (hq : q ≠ (0, 0)) :
    0 < lyapunovPhi r q := by
  rcases q with ⟨q₁, q₂⟩; rcases eq_or_ne q₁ 0 with rfl | hq₁
  · have hq₂ : 0 < (q₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hq)
    simp only [lyapunovPhi]; positivity
  · have hq₁' : 0 < (q₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq₁
    simp only [lyapunovPhi]; exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
lemma lyapunovPhi_mono (hr : 0 ≤ r) {q q' : ℕ × ℕ} (h₁ : q.1 ≤ q'.1) (h₂ : q.2 ≤ q'.2) :
    lyapunovPhi r q ≤ lyapunovPhi r q' :=
  add_le_add (mul_le_mul_of_nonneg_left
    (by nlinarith [show (q.1 : ℝ) ≤ q'.1 by exact_mod_cast h₁, Nat.cast_nonneg (α := ℝ) q.1]) hr)
    (by nlinarith [show (q.2 : ℝ) ≤ q'.2 by exact_mod_cast h₂, Nat.cast_nonneg (α := ℝ) q.2])

private lemma lyapunovPhi_step_one (r : ℝ) (k y : ℕ) :
    lyapunovPhi r (k + 1, y) - lyapunovPhi r (k, y) = r * ((k : ℝ) + 1) := by
  simp only [lyapunovPhi, Nat.cast_add, Nat.cast_one]; ring
private lemma lyapunovPhi_step_two (r : ℝ) (x k : ℕ) :
    lyapunovPhi r (x, k + 1) - lyapunovPhi r (x, k) = (k : ℝ) + 1 := by
  simp only [lyapunovPhi, Nat.cast_add, Nat.cast_one]; ring

lemma abs_lyapunovPhi_sub_le (hr : 0 ≤ r) {q q' : ℕ × ℕ}
    (hstep : Int.natAbs ((q.1 : ℤ) - q'.1) + Int.natAbs ((q.2 : ℤ) - q'.2) ≤ 1) :
    |lyapunovPhi r q' - lyapunovPhi r q| ≤ max r 1 * (1 + (q.1 : ℝ) + (q.2 : ℝ)) := by
  rcases q with ⟨a, b⟩; rcases q' with ⟨a', b'⟩; dsimp only at hstep ⊢
  have hr_le := le_max_left r 1; have h1_le := le_max_right r 1
  rcases (by omega : (a' = a ∧ b' = b) ∨ (a' = a + 1 ∧ b' = b) ∨ (a = a' + 1 ∧ b' = b) ∨
      (a' = a ∧ b' = b + 1) ∨ (a' = a ∧ b = b' + 1)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, sub_self, abs_zero]; positivity
  · rw [h1, h2, lyapunovPhi_step_one, abs_of_nonneg (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  · rw [h1, h2, abs_sub_comm, lyapunovPhi_step_one, abs_of_nonneg (by positivity)]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a', Nat.cast_nonneg (α := ℝ) b']
  · rw [h1, h2, lyapunovPhi_step_two, abs_of_nonneg (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  · rw [h1, h2, abs_sub_comm, lyapunovPhi_step_two, abs_of_nonneg (by positivity)]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a', Nat.cast_nonneg (α := ℝ) b']

private lemma abs_sqrt_step_aux {w c m : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hwm : w ≤ m) (k : ℕ) :
    |Real.sqrt (w * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) + c) -
      Real.sqrt (w * ((k : ℝ) * ((k : ℝ) + 1) / 2) + c)| ≤ Real.sqrt (2 * m) := by
  set b := w * ((k : ℝ) * ((k : ℝ) + 1) / 2) + c; have hb : 0 ≤ b := by positivity
  set a := w * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) + c
  have hab : a - b = w * ((k : ℝ) + 1) := by simp only [a, b]; ring
  have hge : Real.sqrt b ≤ Real.sqrt a :=
    Real.sqrt_le_sqrt (by linarith [show 0 ≤ w * ((k : ℝ) + 1) by positivity])
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  suffices h : Real.sqrt a ≤ Real.sqrt b + Real.sqrt (2 * w) from
    (sub_le_iff_le_add'.mpr h).trans (Real.sqrt_le_sqrt (by linarith))
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt b + Real.sqrt (2 * w))]
  refine Real.sqrt_le_sqrt ?_
  have hmul : w * (k : ℝ) ≤ Real.sqrt b * Real.sqrt (2 * w) := by
    rw [← Real.sqrt_mul hb, ← Real.sqrt_sq (by positivity : 0 ≤ w * (k : ℝ))]
    refine Real.sqrt_le_sqrt ?_; simp only [b]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, show 0 ≤ w ^ 2 * (k : ℝ) by positivity,
      show 0 ≤ c * w by positivity]
  rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt (by positivity : 0 ≤ 2 * w)]; nlinarith

lemma abs_sqrt_lyapunovPhi_sub_le (hr : 0 ≤ r) {q q' : ℕ × ℕ}
    (hstep : Int.natAbs ((q.1 : ℤ) - q'.1) + Int.natAbs ((q.2 : ℤ) - q'.2) ≤ 1) :
    |Real.sqrt (lyapunovPhi r q') - Real.sqrt (lyapunovPhi r q)| ≤ Real.sqrt (2 * max r 1) := by
  rcases q with ⟨a, b⟩; rcases q' with ⟨a', b'⟩; dsimp only at hstep
  have s1 (k y : ℕ) : |Real.sqrt (lyapunovPhi r (k + 1, y)) - Real.sqrt (lyapunovPhi r (k, y))| ≤
      Real.sqrt (2 * max r 1) := by
    rw [show lyapunovPhi r (k + 1, y) =
      r * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) + (y : ℝ) * ((y : ℝ) + 1) / 2 by
      simp only [lyapunovPhi, Nat.cast_add, Nat.cast_one]; ring]
    exact abs_sqrt_step_aux hr (by positivity) (le_max_left r 1) k
  have s2 (x k : ℕ) : |Real.sqrt (lyapunovPhi r (x, k + 1)) - Real.sqrt (lyapunovPhi r (x, k))| ≤
      Real.sqrt (2 * max r 1) := by
    rw [show lyapunovPhi r (x, k + 1) =
        1 * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) + r * ((x : ℝ) * ((x : ℝ) + 1) / 2) by
        simp only [lyapunovPhi, Nat.cast_add, Nat.cast_one]; ring,
      show lyapunovPhi r (x, k) =
        1 * ((k : ℝ) * ((k : ℝ) + 1) / 2) + r * ((x : ℝ) * ((x : ℝ) + 1) / 2) by
        simp only [lyapunovPhi]; ring]
    exact abs_sqrt_step_aux zero_le_one (by positivity) (le_max_right r 1) k
  rcases (by omega : (a' = a ∧ b' = b) ∨ (a' = a + 1 ∧ b' = b) ∨ (a = a' + 1 ∧ b' = b) ∨
      (a' = a ∧ b' = b + 1) ∨ (a' = a ∧ b = b' + 1)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, sub_self, abs_zero]; positivity
  · rw [h1, h2]; exact s1 a b
  · rw [h1, h2, abs_sub_comm]; exact s1 a' b
  · rw [h1, h2]; exact s2 a b
  · rw [h1, h2, abs_sub_comm]; exact s2 a b'

/-- Server-1 excess-capacity margin $\delta_1 = \mu_2 - (\lambda - \mu_1)^+$. -/
def deltaOne (lam μ₁ μ₂ : ℝ) : ℝ := μ₂ - max (lam - μ₁) 0
/-- Server-2 excess-capacity margin $\delta_2 = \mu_1 - (\lambda - \mu_2)^+$. -/
def deltaTwo (lam μ₁ μ₂ : ℝ) : ℝ := μ₁ - max (lam - μ₂) 0
/-- Combined stability margin $\delta_{\min} = \min(\delta_1, \delta_2)$. -/
def deltaMin (lam μ₁ μ₂ : ℝ) : ℝ := min (deltaOne lam μ₁ μ₂) (deltaTwo lam μ₁ μ₂)
lemma deltaMin_eq (lam μ₁ μ₂ : ℝ) : deltaMin lam μ₁ μ₂ = min μ₁ (min μ₂ (μ₁ + μ₂ - lam)) := by
  simp only [deltaMin, deltaOne, deltaTwo]; apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · linarith [min_le_right (μ₂ - max (lam - μ₁) 0) (μ₁ - max (lam - μ₂) 0),
        le_max_right (lam - μ₂) 0]
    · linarith [min_le_left (μ₂ - max (lam - μ₁) 0) (μ₁ - max (lam - μ₂) 0),
        le_max_right (lam - μ₁) 0]
    · linarith [min_le_left (μ₂ - max (lam - μ₁) 0) (μ₁ - max (lam - μ₂) 0),
        le_max_left (lam - μ₁) 0]
  · have hμ₁ := min_le_left μ₁ (min μ₂ (μ₁ + μ₂ - lam))
    have hμ₂ := (min_le_right μ₁ _).trans (min_le_left μ₂ (μ₁ + μ₂ - lam))
    have hst := (min_le_right μ₁ _).trans (min_le_right μ₂ (μ₁ + μ₂ - lam))
    refine le_min ?_ ?_
    · rcases le_total (lam - μ₁) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
        linarith
    · rcases le_total (lam - μ₂) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
        linarith
lemma deltaMin_pos (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) :
    0 < deltaMin lam μ₁ μ₂ := by rw [deltaMin_eq]; exact lt_min hμ₁ (lt_min hμ₂ (by linarith))

/-- Subgeometric drift rate $a_r = \frac{1}{4}\sqrt{\min(r, 1)}\,\delta_{\min}$. -/
noncomputable def driftConstA (lam μ₁ μ₂ r : ℝ) : ℝ :=
  (1 / 4) * Real.sqrt (min r 1) * deltaMin lam μ₁ μ₂
lemma driftConstA_pos (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) :
    0 < driftConstA lam μ₁ μ₂ r := by
  have hm := lt_min hr zero_lt_one; have hd := deltaMin_pos hμ₁ hμ₂ hstab
  simp only [driftConstA]; positivity
/-- Compact-region drift offset $b_r = 2 \max(r, 1)(\max(\mu_1, \mu_2) + \lambda)$. -/
def driftConstB (lam μ₁ μ₂ r : ℝ) : ℝ := 2 * max r 1 * (max μ₁ μ₂ + lam)
lemma driftConstB_pos (hlam : 0 < lam) (hμ₁ : 0 < μ₁) : 0 < driftConstB lam μ₁ μ₂ r := by
  have h1 := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have h2 : 0 < max μ₁ μ₂ + lam := by linarith [le_max_left μ₁ μ₂]
  simp only [driftConstB]; positivity
/-- Weighted queue threshold $\kappa_r = 4 b_r / \delta_{\min}$ defining $\mathcal{C}_r$. -/
noncomputable def kappaBound (lam μ₁ μ₂ r : ℝ) : ℝ :=
  4 * driftConstB lam μ₁ μ₂ r / deltaMin lam μ₁ μ₂
private lemma max_lt_kappaBound (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) : 8 * max r 1 < kappaBound lam μ₁ μ₂ r := by
  have hd := deltaMin_pos hμ₁ hμ₂ hstab
  have hd_lt : deltaMin lam μ₁ μ₂ < max μ₁ μ₂ + lam := by
    rw [deltaMin_eq]; linarith [min_le_left μ₁ (min μ₂ (μ₁ + μ₂ - lam)), le_max_left μ₁ μ₂]
  rw [kappaBound, driftConstB, lt_div_iff₀ hd]
  nlinarith [lt_of_lt_of_le zero_lt_one (le_max_right r 1)]
lemma eight_lt_kappaBound (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) :
    8 < kappaBound lam μ₁ μ₂ r :=
  lt_of_le_of_lt (by linarith [le_max_right r 1]) (max_lt_kappaBound hlam hμ₁ hμ₂ hstab)
lemma max_r_one_lt_kappaBound (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) : max r 1 < kappaBound lam μ₁ μ₂ r :=
  lt_of_le_of_lt (by linarith [le_max_right r 1]) (max_lt_kappaBound hlam hμ₁ hμ₂ hstab)

/-- Foster-Lyapunov set $\mathcal{C}_r = \{q \in \mathbb{N}^2 : r q_1 + q_2 \le \kappa_r\}$. -/
def compactSetC (lam μ₁ μ₂ r : ℝ) : Set (ℕ × ℕ) :=
  {q | r * (q.1 : ℝ) + (q.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r}
@[simp, grind =] lemma mem_compactSetC_iff (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    q ∈ compactSetC lam μ₁ μ₂ r ↔ r * (q.1 : ℝ) + (q.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r := Iff.rfl
/-- Classical decidability of membership in `compactSetC` induced by real linear order. -/
noncomputable instance instDecidableMemCompactSetC (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    Decidable (q ∈ compactSetC lam μ₁ μ₂ r) :=
  inferInstanceAs (Decidable (r * (q.1 : ℝ) + (q.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r))
lemma zero_mem_compactSetC (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) :
    (0, 0) ∈ compactSetC lam μ₁ μ₂ r := by
  simp only [mem_compactSetC_iff, Nat.cast_zero, mul_zero, add_zero]
  linarith [eight_lt_kappaBound (r := r) hlam hμ₁ hμ₂ hstab]
lemma one_zero_mem_compactSetC (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) : (1, 0) ∈ compactSetC lam μ₁ μ₂ r := by
  simp only [mem_compactSetC_iff, Nat.cast_one, Nat.cast_zero, mul_one, add_zero]
  exact (le_max_left r 1).trans (max_r_one_lt_kappaBound hlam hμ₁ hμ₂ hstab).le
lemma zero_one_mem_compactSetC (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) : (0, 1) ∈ compactSetC lam μ₁ μ₂ r := by
  simp only [mem_compactSetC_iff, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add]
  exact (le_max_right r 1).trans (max_r_one_lt_kappaBound hlam hμ₁ hμ₂ hstab).le
private lemma finite_weighted_sublevel {c : ℝ} (hr : 0 < r) :
    {q : ℕ × ℕ | r * (q.1 : ℝ) + (q.2 : ℝ) ≤ c}.Finite := by
  refine ((Finset.Iic ⌊max c 0 / r⌋₊ ×ˢ Finset.Iic ⌊max c 0⌋₊).finite_toSet).subset fun q hq ↦ ?_
  simp only [Set.mem_ofPred_eq] at hq; simp only [coe_product, mem_prod, mem_coe, Finset.mem_Iic]
  have hq2 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg q.2
  exact ⟨Nat.le_floor ((le_div_iff₀' hr).mpr (by linarith [le_max_left c 0])),
    Nat.le_floor (by linarith [le_max_left c 0, show (0 : ℝ) ≤ r * q.1 by positivity])⟩
lemma finite_compactSetC (hr : 0 < r) : (compactSetC lam μ₁ μ₂ r).Finite :=
  finite_weighted_sublevel hr

/-- Queue overflow region $\mathcal{M}_m = \{x \in \mathbb{N}^2 : \max(x_1, x_2) \ge m + 1\}$. -/
def overflowSetM (m : ℕ) : Set (ℕ × ℕ) := {x | m + 1 ≤ max x.1 x.2}
@[simp, grind =] lemma mem_overflowSetM_iff (m : ℕ) (x : ℕ × ℕ) :
    x ∈ overflowSetM m ↔ m + 1 ≤ max x.1 x.2 := Iff.rfl
/-- Outer boundary strip $\mathcal{B}_r = \{q \in \mathbb{N}^2 :
\kappa_r < r q_1 + q_2 \le \kappa_r + \max(r, 1)\}$. -/
def boundarySetB (lam μ₁ μ₂ r : ℝ) : Set (ℕ × ℕ) :=
  {q | kappaBound lam μ₁ μ₂ r < r * (q.1 : ℝ) + (q.2 : ℝ) ∧
    r * (q.1 : ℝ) + (q.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r + max r 1}
@[simp, grind =] lemma mem_boundarySetB_iff (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    q ∈ boundarySetB lam μ₁ μ₂ r ↔ kappaBound lam μ₁ μ₂ r < r * (q.1 : ℝ) + (q.2 : ℝ) ∧
      r * (q.1 : ℝ) + (q.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r + max r 1 := Iff.rfl
lemma finite_boundarySetB (hr : 0 < r) : (boundarySetB lam μ₁ μ₂ r).Finite :=
  (finite_weighted_sublevel hr).subset fun _ hq ↦ hq.2
lemma disjoint_compactSetC_boundarySetB (lam μ₁ μ₂ r : ℝ) :
    Disjoint (compactSetC lam μ₁ μ₂ r) (boundarySetB lam μ₁ μ₂ r) :=
  Set.disjoint_left.mpr fun _ hC hB ↦ not_lt_of_ge hC hB.1
lemma mem_compactSetC_union_boundarySetB_of_step (hr : 0 ≤ r) {q q' : ℕ × ℕ}
    (hq : q ∈ compactSetC lam μ₁ μ₂ r)
    (hstep : Int.natAbs ((q.1 : ℤ) - q'.1) + Int.natAbs ((q.2 : ℤ) - q'.2) ≤ 1) :
    q' ∈ compactSetC lam μ₁ μ₂ r ∪ boundarySetB lam μ₁ μ₂ r := by
  have hw : r * (q'.1 : ℝ) + (q'.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r + max r 1 := by
    rcases q with ⟨a, b⟩; rcases q' with ⟨a', b'⟩; simp only [mem_compactSetC_iff] at hq
    dsimp only at hstep ⊢
    rcases (by omega : (a' ≤ a ∧ b' ≤ b) ∨ (a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1)) with
      ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · nlinarith [show (a' : ℝ) ≤ a by exact_mod_cast h1, show (b' : ℝ) ≤ b by exact_mod_cast h2,
        le_max_right r 1]
    · push_cast; linarith [le_max_left r 1]
    · push_cast; linarith [le_max_right r 1]
  exact if hle : r * (q'.1 : ℝ) + (q'.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r
    then Or.inl hle else Or.inr ⟨not_le.mp hle, hw⟩
lemma mem_compactSetC_union_boundarySetB_of_sedRateKernel_ne_zero (hr : 0 ≤ r) {q q' : ℕ × ℕ}
    (hq : q ∈ compactSetC lam μ₁ μ₂ r) (hne : sedRateKernel lam μ₁ μ₂ r q q' ≠ 0) :
    q' ∈ compactSetC lam μ₁ μ₂ r ∪ boundarySetB lam μ₁ μ₂ r :=
  mem_compactSetC_union_boundarySetB_of_step hr hq (stepDist_le_one_of_sedRateKernel_ne_zero hne)

/-- Exponential supermartingale exponent $\theta_r$. -/
noncomputable def thetaExp (lam μ₁ μ₂ r : ℝ) : ℝ :=
  min (Real.log 2 / Real.sqrt (2 * max r 1))
    (driftConstA lam μ₁ μ₂ r / (4 * max r 1 * (lam + μ₁ + μ₂)))
lemma thetaExp_pos (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂)
    (hr : 0 < r) : 0 < thetaExp lam μ₁ μ₂ r := by
  have hm := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha := driftConstA_pos hμ₁ hμ₂ hstab hr; exact lt_min (by positivity) (by positivity)

/-- Lower bound $p_r$ on draining to $(0, 0)$ from $\mathcal{C}_r$ before $\mathcal{B}_r$. -/
noncomputable def emptyProbP (lam μ₁ μ₂ r : ℝ) : ℝ :=
  (min μ₁ μ₂ / (lam + min μ₁ μ₂)) ^ (kappaBound lam μ₁ μ₂ r * max (1 / r) 1)
lemma emptyProbP_mem_Ioo (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) :
    0 < emptyProbP lam μ₁ μ₂ r ∧ emptyProbP lam μ₁ μ₂ r < 1 := by
  have hm := lt_min hμ₁ hμ₂; have hb0 : 0 < min μ₁ μ₂ / (lam + min μ₁ μ₂) := by positivity
  have hexp := mul_pos (lt_trans (by norm_num) (eight_lt_kappaBound (r := r) hlam hμ₁ hμ₂ hstab))
    (lt_of_lt_of_le zero_lt_one (le_max_right (1 / r) 1))
  exact ⟨Real.rpow_pos_of_pos hb0 _,
    Real.rpow_lt_one hb0.le ((div_lt_one (by linarith)).mpr (by linarith)) hexp⟩

/-- Upper bound $\xi_r$ on $\phi_r(y)$ over $y \in \mathcal{B}_r$. -/
noncomputable def boundaryXi (lam μ₁ μ₂ r : ℝ) : ℝ :=
  max (1 / r) 1 * (kappaBound lam μ₁ μ₂ r + max r 1) ^ 2 + kappaBound lam μ₁ μ₂ r + max r 1
lemma lyapunovPhi_le_of_weighted_sum (hr : 0 < r) (q : ℕ × ℕ) :
    lyapunovPhi r q ≤
      max (1 / r) 1 * (r * (q.1 : ℝ) + (q.2 : ℝ)) ^ 2 + (r * (q.1 : ℝ) + (q.2 : ℝ)) := by
  have h1 : 1 / r ≤ max (1 / r) 1 := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max (1 / r) 1 := le_max_right _ _
  have hsq : r * (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 ≤
      max (1 / r) 1 * (r * (q.1 : ℝ) + (q.2 : ℝ)) ^ 2 := by
    have hmul : (1 / r) * (r ^ 2 * (q.1 : ℝ) ^ 2) = r * (q.1 : ℝ) ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (r * (q.1 : ℝ))),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (q.2 : ℝ)),
      show 0 ≤ 2 * r * (q.1 : ℝ) * (q.2 : ℝ) by positivity]
  simp only [lyapunovPhi]
  nlinarith [show (0 : ℝ) ≤ r * q.1 by positivity, Nat.cast_nonneg (α := ℝ) q.2]
private lemma lyapunovPhi_le_boundaryXi_union (hr : 0 < r) {y : ℕ × ℕ}
    (hy : y ∈ compactSetC lam μ₁ μ₂ r ∪ boundarySetB lam μ₁ μ₂ r) :
    lyapunovPhi r y ≤ boundaryXi lam μ₁ μ₂ r := by
  have hw0 : 0 ≤ r * (y.1 : ℝ) + (y.2 : ℝ) := by positivity
  have hw : r * (y.1 : ℝ) + (y.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r + max r 1 :=
    hy.elim (fun hC ↦ by simp only [mem_compactSetC_iff] at hC; linarith [le_max_right r 1])
      And.right
  refine (lyapunovPhi_le_of_weighted_sum hr y).trans ?_
  simp only [boundaryXi]; nlinarith [sq_le_sq' (by linarith) hw, le_max_right (1 / r) 1]
lemma lyapunovPhi_le_boundaryXi (hr : 0 < r) {y : ℕ × ℕ} (hy : y ∈ boundarySetB lam μ₁ μ₂ r) :
    lyapunovPhi r y ≤ boundaryXi lam μ₁ μ₂ r := lyapunovPhi_le_boundaryXi_union hr (Or.inr hy)
lemma sqrt_lyapunovPhi_ge_of_mem_overflowSetM (hr : 0 < r) {m : ℕ} {y : ℕ × ℕ}
    (hy : y ∈ overflowSetM m) :
    (m : ℝ) * Real.sqrt (min r 1 / 2) ≤ Real.sqrt (lyapunovPhi r y) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg m), ← Real.sqrt_mul (sq_nonneg (m : ℝ))]
  refine Real.sqrt_le_sqrt ?_; rcases le_max_iff.mp (mem_overflowSetM_iff m y |>.mp hy) with h1 | h2
  · have hm : (m : ℝ) ≤ y.1 := by exact_mod_cast (Nat.le_succ m).trans h1
    have hm1 := mul_le_mul (min_le_left r 1)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) ^ 2 ≤ (y.1 : ℝ) * ((y.1 : ℝ) + 1))
      (sq_nonneg _) hr.le
    simp only [lyapunovPhi]; nlinarith [show 0 ≤ (y.2 : ℝ) * ((y.2 : ℝ) + 1) / 2 by positivity]
  · have hm : (m : ℝ) ≤ y.2 := by exact_mod_cast (Nat.le_succ m).trans h2
    have hm2 := mul_le_mul (min_le_right r 1)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) ^ 2 ≤ (y.2 : ℝ) * ((y.2 : ℝ) + 1))
      (sq_nonneg _) zero_le_one
    simp only [lyapunovPhi]
    nlinarith [show 0 ≤ r * ((y.1 : ℝ) * ((y.1 : ℝ) + 1) / 2) by positivity]
lemma disjoint_compactSetC_union_boundarySetB_overflowSetM {m : ℕ} (hr : 0 < r)
    (hsep : Real.sqrt (boundaryXi lam μ₁ μ₂ r) < (m : ℝ) * Real.sqrt (min r 1 / 2)) :
    Disjoint (compactSetC lam μ₁ μ₂ r ∪ boundarySetB lam μ₁ μ₂ r) (overflowSetM m) :=
  Set.disjoint_left.mpr fun y hyCB hyM ↦
    not_lt_of_ge (sqrt_lyapunovPhi_ge_of_mem_overflowSetM (y := y) hr hyM)
      ((Real.sqrt_le_sqrt (lyapunovPhi_le_boundaryXi_union hr hyCB)).trans_lt hsep)

/-- Drain-horizon scale $\ell_r = \lceil \max(1/r, 1)\kappa_r \rceil / \min(\mu_1, \mu_2)$. -/
noncomputable def hitStepEll (lam μ₁ μ₂ r : ℝ) : ℝ :=
  (⌈max (1 / r) 1 * kappaBound lam μ₁ μ₂ r⌉₊ : ℝ) / min μ₁ μ₂
lemma hitStepEll_pos (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) :
    0 < hitStepEll lam μ₁ μ₂ r := by
  have hk := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right (1 / r) 1))
    (lt_trans (by norm_num) (eight_lt_kappaBound (r := r) hlam hμ₁ hμ₂ hstab))
  have hceil := hk.trans_le (Nat.le_ceil _); have hm := lt_min hμ₁ hμ₂
  simp only [hitStepEll]; positivity

/-- First-moment bound $\beta_r(q)$ for the return time $T_{(0,0)}$. -/
noncomputable def betaBound (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) : ℝ :=
  2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r q) + (emptyProbP lam μ₁ μ₂ r)⁻¹ *
    (2 * hitStepEll lam μ₁ μ₂ r * Real.exp (lam * hitStepEll lam μ₁ μ₂ r) +
      2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (boundaryXi lam μ₁ μ₂ r))
/-- Second-moment bound $\gamma_r(q)$ for the return time $T_{(0,0)}$. -/
noncomputable def gammaBound (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) : ℝ :=
  8 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q + 16 * (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 *
    (8 * hitStepEll lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r) +
      4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r)
lemma betaBound_mono (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r)
    {q q' : ℕ × ℕ} (h₁ : q.1 ≤ q'.1) (h₂ : q.2 ≤ q'.2) :
    betaBound lam μ₁ μ₂ r q ≤ betaBound lam μ₁ μ₂ r q' := by
  have ha := (driftConstA_pos (r := r) hμ₁ hμ₂ hstab hr).le
  simp only [betaBound]; gcongr; exact lyapunovPhi_mono hr.le h₁ h₂
lemma gammaBound_mono (hr : 0 ≤ r) {q q' : ℕ × ℕ} (h₁ : q.1 ≤ q'.1) (h₂ : q.2 ≤ q'.2) :
    gammaBound lam μ₁ μ₂ r q ≤ gammaBound lam μ₁ μ₂ r q' := by
  simp only [gammaBound]; gcongr; exact lyapunovPhi_mono hr h₁ h₂

private lemma continuousOn_inv_max_one : ContinuousOn (fun r : ℝ ↦ max (1 / r) 1) (Set.Ioi 0) :=
  (continuous_id.max continuous_const).comp_continuousOn
    (continuousOn_const.div continuousOn_id fun _ hr ↦ ne_of_gt hr)
private lemma continuous_kappaBound (lam μ₁ μ₂ : ℝ) : Continuous (kappaBound lam μ₁ μ₂) :=
  (((continuous_const.mul (continuous_id.max continuous_const)).mul continuous_const).const_mul
    4).div_const _
private lemma continuous_driftConstA (lam μ₁ μ₂ : ℝ) : Continuous (driftConstA lam μ₁ μ₂) :=
  (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.min continuous_const))).mul
    continuous_const
lemma continuousOn_thetaExp (hsum : lam + μ₁ + μ₂ ≠ 0) :
    ContinuousOn (thetaExp lam μ₁ μ₂) (Set.Ioi 0) := by
  have hc_max : Continuous (fun r : ℝ ↦ max r 1) := continuous_id.max continuous_const
  have hc1 : Continuous (fun r : ℝ ↦ Real.log 2 / Real.sqrt (2 * max r 1)) :=
    continuous_const.div (Real.continuous_sqrt.comp (continuous_const.mul hc_max)) fun r ↦
      (Real.sqrt_pos.mpr (by linarith [le_max_right r 1])).ne'
  have hc2 : Continuous (fun r : ℝ ↦ driftConstA lam μ₁ μ₂ r / (4 * max r 1 * (lam + μ₁ + μ₂))) :=
    (continuous_driftConstA lam μ₁ μ₂).div ((continuous_const.mul hc_max).mul continuous_const)
      fun r ↦ mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [le_max_right r 1])) hsum
  exact (hc1.min hc2).continuousOn
lemma continuousOn_emptyProbP (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ContinuousOn (emptyProbP lam μ₁ μ₂) (Set.Ioi 0) :=
  continuousOn_const.rpow
    ((continuous_kappaBound lam μ₁ μ₂).continuousOn.mul continuousOn_inv_max_one)
    fun _ _ ↦ Or.inl (div_ne_zero (lt_min hμ₁ hμ₂).ne' (by linarith [lt_min hμ₁ hμ₂]))
lemma continuousOn_boundaryXi (lam μ₁ μ₂ : ℝ) :
    ContinuousOn (boundaryXi lam μ₁ μ₂) (Set.Ioi 0) := by
  have hc_max : ContinuousOn (fun r : ℝ ↦ max r 1) (Set.Ioi 0) :=
    (continuous_id.max continuous_const).continuousOn
  have hc_kap := (continuous_kappaBound lam μ₁ μ₂).continuousOn (s := Set.Ioi 0)
  exact ((continuousOn_inv_max_one.mul ((hc_kap.add hc_max).pow 2)).add hc_kap).add hc_max

private noncomputable def hitStepEllUp (lam μ₁ μ₂ r : ℝ) : ℝ :=
  (max (1 / r) 1 * kappaBound lam μ₁ μ₂ r + 1) / min μ₁ μ₂
private lemma continuousOn_hitStepEllUp (lam μ₁ μ₂ : ℝ) :
    ContinuousOn (hitStepEllUp lam μ₁ μ₂) (Set.Ioi 0) :=
  ((continuousOn_inv_max_one.mul (continuous_kappaBound lam μ₁ μ₂).continuousOn).add
    continuousOn_const).div_const _
private lemma hitStepEll_le_up (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) : hitStepEll lam μ₁ μ₂ r ≤ hitStepEllUp lam μ₁ μ₂ r :=
  div_le_div_of_nonneg_right (Nat.ceil_lt_add_one <| mul_nonneg
    (by linarith [le_max_right (1 / r) 1])
    (lt_trans (by norm_num) (eight_lt_kappaBound (r := r) hlam hμ₁ hμ₂ hstab)).le).le
    (lt_min hμ₁ hμ₂).le
private lemma bddAbove_image_Icc_of_le (f g : ℝ → ℝ) {rMin rMax : ℝ} (hrMin : 0 < rMin)
    (hg : ContinuousOn g (Set.Ioi 0)) (hle : ∀ r, f r ≤ g r) :
    BddAbove (f '' Set.Icc rMin rMax) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hg.mono fun r hr ↦ lt_of_lt_of_le hrMin hr.1 : ContinuousOn g (Set.Icc rMin rMax))
  exact ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact (hle r).trans (hM ⟨r, hr, rfl⟩)⟩

/-- Local upper boundedness of `betaBound` on compact subintervals of $(0, \infty)$. -/
theorem bddAbove_betaBound_Icc {rMin rMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hrMin : 0 < rMin) (q : ℕ × ℕ) :
    BddAbove ((fun r ↦ betaBound lam μ₁ μ₂ r q) '' Set.Icc rMin rMax) := by
  let g : ℝ → ℝ := fun r ↦ 2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (lyapunovPhi r q) +
    (emptyProbP lam μ₁ μ₂ r)⁻¹ *
      (2 * hitStepEllUp lam μ₁ μ₂ r * Real.exp (lam * hitStepEllUp lam μ₁ μ₂ r) +
        2 * (driftConstA lam μ₁ μ₂ r)⁻¹ * Real.sqrt (boundaryXi lam μ₁ μ₂ r))
  have hc_a : ContinuousOn (fun r ↦ (driftConstA lam μ₁ μ₂ r)⁻¹) (Set.Ioi 0) :=
    (continuous_driftConstA lam μ₁ μ₂).continuousOn.inv₀ fun _ hr ↦
      (driftConstA_pos hμ₁ hμ₂ hstab hr).ne'
  have hc_p : ContinuousOn (fun r ↦ (emptyProbP lam μ₁ μ₂ r)⁻¹) (Set.Ioi 0) :=
    (continuousOn_emptyProbP hlam hμ₁ hμ₂).inv₀ fun _ _ ↦
      (emptyProbP_mem_Ioo hlam hμ₁ hμ₂ hstab).1.ne'
  have hc_e := continuousOn_hitStepEllUp lam μ₁ μ₂
  have hc_phi : ContinuousOn (fun r ↦ Real.sqrt (lyapunovPhi r q)) (Set.Ioi 0) :=
    (Real.continuous_sqrt.comp ((continuous_id.mul continuous_const).add
      continuous_const)).continuousOn
  refine bddAbove_image_Icc_of_le _ g hrMin
    (((continuousOn_const.mul hc_a).mul hc_phi).add <| hc_p.mul <|
      ((continuousOn_const.mul hc_e).mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hc_e))).add <| (continuousOn_const.mul hc_a).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_boundaryXi lam μ₁ μ₂))) fun r ↦ ?_
  have hell_le := hitStepEll_le_up (r := r) hlam hμ₁ hμ₂ hstab
  have hell_pos := (hitStepEll_pos (r := r) hlam hμ₁ hμ₂ hstab).le
  have hup_pos : 0 ≤ 2 * hitStepEllUp lam μ₁ μ₂ r := by linarith
  have hp_pos := (emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab).1.le
  simp only [betaBound, g]; gcongr

/-- Local upper boundedness of `gammaBound` on compact subintervals of $(0, \infty)$. -/
theorem bddAbove_gammaBound_Icc {rMin rMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hrMin : 0 < rMin) (q : ℕ × ℕ) :
    BddAbove ((fun r ↦ gammaBound lam μ₁ μ₂ r q) '' Set.Icc rMin rMax) := by
  let g : ℝ → ℝ := fun r ↦ 8 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * lyapunovPhi r q +
    16 * (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 *
      (8 * hitStepEllUp lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEllUp lam μ₁ μ₂ r) +
        4 * (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 * boundaryXi lam μ₁ μ₂ r)
  have hc_a : ContinuousOn (fun r ↦ (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2) (Set.Ioi 0) :=
    ((continuous_driftConstA lam μ₁ μ₂).continuousOn.inv₀ fun _ hr ↦
      (driftConstA_pos hμ₁ hμ₂ hstab hr).ne').pow 2
  have hc_p : ContinuousOn (fun r ↦ (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2) (Set.Ioi 0) :=
    ((continuousOn_emptyProbP hlam hμ₁ hμ₂).inv₀ fun _ _ ↦
      (emptyProbP_mem_Ioo hlam hμ₁ hμ₂ hstab).1.ne').pow 2
  have hc_e := continuousOn_hitStepEllUp lam μ₁ μ₂
  have hc_phi : ContinuousOn (fun r ↦ lyapunovPhi r q) (Set.Ioi 0) :=
    ((continuous_id.mul continuous_const).add continuous_const).continuousOn
  refine bddAbove_image_Icc_of_le _ g hrMin
    (((continuousOn_const.mul hc_a).mul hc_phi).add <| (continuousOn_const.mul hc_p).mul <|
      ((continuousOn_const.mul (hc_e.pow 2)).mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hc_e))).add <|
        (continuousOn_const.mul hc_a).mul (continuousOn_boundaryXi lam μ₁ μ₂)) fun r ↦ ?_
  have hell_le := hitStepEll_le_up (r := r) hlam hμ₁ hμ₂ hstab
  have hell_pos := (hitStepEll_pos (r := r) hlam hμ₁ hμ₂ hstab).le
  simp only [gammaBound, g]; gcongr

end Section4

private lemma drift_regime_bound {x y c₁ c₂ μa μb lam δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ μb - max (lam - μa) 0) (hreg : x + c₁ ≤ y + c₂) :
    lam * (x + c₁) - μa * x - μb * y ≤
      -(x + y) * (δ / 2) + ((c₂ - c₁) / 2 * (μb + max (lam - μa) 0) + c₁ * lam) := by
  set p := max (lam - μa) 0; have hp0 : 0 ≤ p := le_max_right _ _
  have hm1 := (mul_le_mul_of_nonneg_left (le_max_left (lam - μa) 0) hx).trans
    (mul_le_mul_of_nonneg_right (by linarith : x ≤ y + c₂ - c₁) hp0)
  have hm2 := mul_le_mul_of_nonneg_right (by linarith : x + c₁ - c₂ ≤ y) (hδ0.trans hδ)
  have hm3 := mul_le_mul_of_nonneg_left hδ (by linarith : 0 ≤ x + y)
  linarith

/-- Subgeometric Foster-Lyapunov drift inequality
$(\mathcal{L}_r \phi_r)(q) \le -a_r \sqrt{\phi_r(q)} + b_r \mathbf{1}_{q \in \mathcal{C}_r}$. -/
theorem lem_lyap_subgeom_drift {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    sedGenerator lam μ₁ μ₂ r (lyapunovPhi r) q ≤
      -driftConstA lam μ₁ μ₂ r * Real.sqrt (lyapunovPhi r q) +
        if q ∈ compactSetC lam μ₁ μ₂ r then driftConstB lam μ₁ μ₂ r else 0 := by
  rcases q with ⟨q₁, q₂⟩; have hδ := deltaMin_pos hμ₁ hμ₂ hstab
  have hd1 : (if 0 < q₁ then μ₁ * (lyapunovPhi r (q₁ - 1, q₂) - lyapunovPhi r (q₁, q₂)) else 0) =
      -μ₁ * r * (q₁ : ℝ) := by
    rcases q₁ with - | k
    · simp
    · simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      rw [← neg_sub, lyapunovPhi_step_one]; ring
  have hd2 : (if 0 < q₂ then μ₂ * (lyapunovPhi r (q₁, q₂ - 1) - lyapunovPhi r (q₁, q₂)) else 0) =
      -μ₂ * (q₂ : ℝ) := by
    rcases q₂ with - | k
    · simp
    · simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      rw [← neg_sub, lyapunovPhi_step_two]; ring
  have hstep1 : sedGenerator lam μ₁ μ₂ r (lyapunovPhi r) (q₁, q₂) ≤
      -(r * (q₁ : ℝ) + (q₂ : ℝ)) * (deltaMin lam μ₁ μ₂ / 2) + driftConstB lam μ₁ μ₂ r := by
    simp only [sedGenerator]; rw [lyapunovPhi_step_one, lyapunovPhi_step_two, hd1, hd2]
    by_cases hreg : r * ((q₁ : ℝ) + 1) ≤ (q₂ : ℝ) + 1
    · simp only [hreg, not_lt.mpr hreg, ↓reduceIte, add_zero]
      have hb := drift_regime_bound (by positivity : 0 ≤ r * (q₁ : ℝ)) (Nat.cast_nonneg q₂)
        hδ.le (min_le_left _ _) (by linarith : r * (q₁ : ℝ) + r ≤ (q₂ : ℝ) + 1)
      have hc : (1 - r) / 2 * (μ₂ + max (lam - μ₁) 0) + r * lam ≤ driftConstB lam μ₁ μ₂ r := by
        have hp_lam : max (lam - μ₁) 0 ≤ lam := max_le (by linarith) hlam.le
        simp only [driftConstB]; rcases le_total r 1 with hr1 | hr1 <;>
          [rw [max_eq_right hr1]; rw [max_eq_left hr1]] <;>
          nlinarith [le_max_left μ₁ μ₂, le_max_right μ₁ μ₂, le_max_right (lam - μ₁) 0]
      linarith
    · have hlt := not_le.mp hreg; simp only [hreg, hlt, ↓reduceIte, zero_add]
      have hb := drift_regime_bound (Nat.cast_nonneg q₂) (by positivity : 0 ≤ r * (q₁ : ℝ))
        hδ.le (min_le_right _ _) (by linarith : (q₂ : ℝ) + 1 ≤ r * (q₁ : ℝ) + r)
      have hc : (r - 1) / 2 * (μ₁ + max (lam - μ₂) 0) + 1 * lam ≤ driftConstB lam μ₁ μ₂ r := by
        have hp_lam : max (lam - μ₂) 0 ≤ lam := max_le (by linarith) hlam.le
        simp only [driftConstB]; rcases le_total r 1 with hr1 | hr1 <;>
          [rw [max_eq_right hr1]; rw [max_eq_left hr1]] <;>
          nlinarith [le_max_left μ₁ μ₂, le_max_right μ₁ μ₂, le_max_right (lam - μ₂) 0]
      linarith
  have hstep2 : -(r * (q₁ : ℝ) + (q₂ : ℝ)) * (deltaMin lam μ₁ μ₂ / 2) + driftConstB lam μ₁ μ₂ r ≤
      -(r * (q₁ : ℝ) + (q₂ : ℝ)) * (deltaMin lam μ₁ μ₂ / 4) +
        if (q₁, q₂) ∈ compactSetC lam μ₁ μ₂ r then driftConstB lam μ₁ μ₂ r else 0 := by
    split_ifs with hC
    · nlinarith [show 0 ≤ r * (q₁ : ℝ) + (q₂ : ℝ) by positivity]
    · simp only [mem_compactSetC_iff, not_le] at hC; rw [kappaBound, div_lt_iff₀ hδ] at hC; linarith
  have hstep3 : Real.sqrt (min r 1) * Real.sqrt (lyapunovPhi r (q₁, q₂)) ≤
      r * (q₁ : ℝ) + (q₂ : ℝ) := by
    rw [← Real.sqrt_mul (le_min hr.le zero_le_one),
      ← Real.sqrt_sq (by positivity : 0 ≤ r * (q₁ : ℝ) + (q₂ : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    have hn (n : ℕ) : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) ^ 2 := by
      rcases n with - | k <;>
        [norm_num; (simp only [Nat.cast_add, Nat.cast_one]; nlinarith [Nat.cast_nonneg (α := ℝ) k])]
    have hmr : min r 1 * r ≤ r ^ 2 := by
      rcases le_total r 1 with h | h <;>
        [(rw [min_eq_left h]; ring_nf; exact le_rfl); (rw [min_eq_right h]; nlinarith)]
    have ht1 : min r 1 * (r * ((q₁ : ℝ) * ((q₁ : ℝ) + 1) / 2)) ≤ r ^ 2 * (q₁ : ℝ) ^ 2 := by
      rw [← mul_assoc]; exact mul_le_mul hmr (hn q₁) (by positivity) (sq_nonneg r)
    have ht2 := mul_le_mul (min_le_right r 1) (hn q₂) (by positivity) zero_le_one
    simp only [lyapunovPhi]; nlinarith [show 0 ≤ 2 * r * (q₁ : ℝ) * (q₂ : ℝ) by positivity]
  have hmul := mul_le_mul_of_nonneg_right hstep3 (by positivity : 0 ≤ deltaMin lam μ₁ μ₂ / 4)
  refine (hstep1.trans hstep2).trans ?_; simp only [driftConstA]; linarith

/-- Outside $\mathcal{C}_r$, the square-root Lyapunov function $\sqrt{\phi_r}$ has uniform negative
drift $(\mathcal{L}_r \sqrt{\phi_r})(q) \le -a_r / 2$. -/
theorem sedGenerator_sqrt_lyapunovPhi_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {q : ℕ × ℕ}
    (hq : q ∉ compactSetC lam μ₁ μ₂ r) :
    sedGenerator lam μ₁ μ₂ r (fun x ↦ Real.sqrt (lyapunovPhi r x)) q ≤
      -driftConstA lam μ₁ μ₂ r / 2 := by
  have hphi : 0 < lyapunovPhi r q :=
    lyapunovPhi_pos_of_ne_zero hr fun h0 ↦ hq (h0 ▸ zero_mem_compactSetC hlam hμ₁ hμ₂ hstab)
  have hsqrt_pos : 0 < Real.sqrt (lyapunovPhi r q) := Real.sqrt_pos.mpr hphi
  have term_le (w : ℝ) (hw : 0 ≤ w) (q' : ℕ × ℕ) (P : Prop) [Decidable P] :
      (if P then w * (Real.sqrt (lyapunovPhi r q') - Real.sqrt (lyapunovPhi r q)) else 0) ≤
        (if P then w * (lyapunovPhi r q' - lyapunovPhi r q) else 0) /
          (2 * Real.sqrt (lyapunovPhi r q)) := by
    split_ifs
    · rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) hw
      nlinarith [sq_nonneg (Real.sqrt (lyapunovPhi r q') - Real.sqrt (lyapunovPhi r q)),
        Real.sq_sqrt (lyapunovPhi_nonneg hr.le q'), Real.sq_sqrt hphi.le]
    · simp
  have hgen_le : sedGenerator lam μ₁ μ₂ r (fun x ↦ Real.sqrt (lyapunovPhi r x)) q ≤
      sedGenerator lam μ₁ μ₂ r (lyapunovPhi r) q / (2 * Real.sqrt (lyapunovPhi r q)) := by
    simp only [sedGenerator]
    exact (add_le_add (add_le_add (add_le_add (term_le lam hlam.le _ _) (term_le lam hlam.le _ _))
      (term_le μ₁ hμ₁.le _ _)) (term_le μ₂ hμ₂.le _ _)).trans_eq (by ring)
  have hdrift := lem_lyap_subgeom_drift hlam hμ₁ hμ₂ hstab hr q
  rw [ite_eq_right_iff.mpr fun hC ↦ absurd hC hq, add_zero] at hdrift
  exact hgen_le.trans ((div_le_iff₀ (by positivity)).mpr (hdrift.trans_eq (by ring)))

end Papers.arxiv_2609_06881
