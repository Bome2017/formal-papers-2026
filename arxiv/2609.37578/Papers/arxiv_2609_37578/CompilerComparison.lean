module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.InnerPID
public import Papers.arxiv_2609_37578.MultipermInner
public import Papers.arxiv_2609_37578.OuterCompiler
public import Papers.arxiv_2609_37578.SystematicPID
public import Papers.arxiv_2609_37578.SystematicSID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Direct Confusability-Graph Baselines and Redundancy Comparisons

Formalizes Sections 6.2–6.4 (`subsec:direct-baselines`, `subsec:inner-impact`,
`tab:comparison-general`, `subsec:comparison-advantages`) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `baselineSIDDegreeBound`, `sidConfusabilityGraph_degree_le_baseline`,
  `baselinePIDDegreeBound`, `pidConfusabilityGraph_degree_le_baseline`,
  `baselineInnerSIDSyndrome`, `baselineSIDSpaceCard`, `baselineSystematicSIDEnc`,
  `baselineSystematicSIDCode`, `baselineSystematicSIDDec`, `baseline_systematic_sid`,
  `baselineInnerPIDSyndrome`, `baselinePIDSpaceCard`, `baselineSystematicPIDEnc`,
  `baselineSystematicPIDCode`, `baselineSystematicPIDDec`, `baseline_systematic_pid`:
  direct confusability-graph coloring baselines achieving $(5t + 1)\log_2 n + O_t(1)$ for SIDs
  and $(7t + 1)\log_2 n + O_t(1)$ for PIDs (`subsec:direct-baselines`, `eq:direct-sid-degree`,
  `eq:direct-pid-degree`).
- `comparison_inner_structure_gains`, `comparison_redundancy_savings`,
  `comparison_two_deletions`, `comparison_intended_domain_four`: quantitative redundancy savings of
  $(t + 1)\log_2 n + O_t(1)$ (SID) and $2\log_2 n + O_t(1)$ (PID), $t = 2$ numerical evaluation,
  and non-degenerate intended-domain checks (`subsec:inner-impact`, `tab:comparison-general`,
  `subsec:comparison-advantages`).

## Source correspondence

- `main_paper/comparison.tex` (`subsec:direct-baselines`, `eq:direct-sid-degree`,
  `eq:direct-pid-degree`, `subsec:inner-impact`, `tab:comparison-general`,
  `subsec:comparison-advantages`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 0. Private Helpers -/

private lemma nat_mul_add_eq_iff {q a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < q) (hb₂ : b₂ < q) :
    a₁ * q + b₁ = a₂ * q + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have := Nat.mul_le_mul_right q hlt; rw [Nat.succ_mul] at this; omega
    · exact heq
    · have := Nat.mul_le_mul_right q hgt; rw [Nat.succ_mul] at this; omega
  exact ⟨ha, by rw [ha] at h; omega⟩

private def zmodPairFin (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) : Fin (q ^ 2) :=
  ⟨p.1.val * q + p.2.val, by nlinarith [ZMod.val_lt p.1, ZMod.val_lt p.2]⟩

private lemma zmodPairFin_injective (q : ℕ) [NeZero q] :
    Function.Injective (zmodPairFin q) := fun p₁ p₂ h ↦ by
  obtain ⟨h1, h2⟩ := (nat_mul_add_eq_iff (ZMod.val_lt p₁.2) (ZMod.val_lt p₂.2)).mp
    (congrArg Fin.val h)
  exact Prod.ext (ZMod.val_injective q h1) (ZMod.val_injective q h2)

private lemma isPermDelCode_fiber_of_eq_iff (model : PermDelModel) {n t M : ℕ}
    {α : Type*} [DecidableEq α] (syn : Equiv.Perm (Fin n) → α)
    (κ : Equiv.Perm (Fin n) → Fin M)
    (heq : ∀ μ ν : Equiv.Perm (Fin n), κ μ = κ ν ↔ syn μ = syn ν)
    (hsyn : ∀ a : α, IsPermDelCode model t (Finset.univ.filter fun μ ↦ syn μ = a))
    (j : Fin M) :
    IsPermDelCode model t (Finset.univ.filter fun μ ↦ κ μ = j) := by
  by_cases hne : (Finset.univ.filter fun μ : Equiv.Perm (Fin n) ↦ κ μ = j).Nonempty
  · obtain ⟨μ₀, hμ₀⟩ := hne
    have hj : κ μ₀ = j := (Finset.mem_filter.mp hμ₀).2
    have hset : (Finset.univ.filter fun μ : Equiv.Perm (Fin n) ↦ κ μ = j) =
        Finset.univ.filter fun μ ↦ syn μ = syn μ₀ := by
      ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hj, heq]
    rw [hset]
    exact hsyn (syn μ₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    cases model
    · rw [isPermDelCode_sid, isSIDCode_iff]; simp
    · rw [isPermDelCode_pid, isPIDCode_iff]; simp

/-! ### 1. Direct Confusability-Graph Coloring Baselines (`subsec:direct-baselines`) -/

/-- Maximum-degree bound $K_{n,t}^{\mathrm{SID},\mathrm{base}} = t! \binom{n}{t}^2$ for the
unconstrained SID confusability graph $G_{n,t}^{\mathrm{SID}}$ (`eq:direct-sid-degree`). -/
def baselineSIDDegreeBound (n t : ℕ) : ℕ :=
  t.factorial * (n.choose t) ^ 2

lemma baselineSIDDegreeBound_def (n t : ℕ) :
    baselineSIDDegreeBound n t = t.factorial * (n.choose t) ^ 2 := by rfl

/-- Polynomial upper bound $K_{n,t}^{\mathrm{SID},\mathrm{base}} \le t! n^{2t}$
(`eq:direct-sid-degree`). -/
theorem baselineSIDDegreeBound_le (n t : ℕ) :
    baselineSIDDegreeBound n t ≤ t.factorial * n ^ (2 * t) := by
  have hc : n.choose t ≤ n ^ t := mpChoose_le_pow_self n t
  calc baselineSIDDegreeBound n t
      = t.factorial * (n.choose t) ^ 2 := by rw [baselineSIDDegreeBound_def]
    _ ≤ t.factorial * (n ^ t) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)
    _ = t.factorial * n ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]

/-- Every vertex of $G_{n,t}^{\mathrm{SID}}$ has degree at most
$K_{n,t}^{\mathrm{SID},\mathrm{base}} = t! \binom{n}{t}^2$ for $t \le n$
(`eq:direct-sid-degree`). -/
theorem sidConfusabilityGraph_degree_le_baseline {n t : ℕ} (hn : t ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (sidConfusabilityGraph n t).degree π ≤ baselineSIDDegreeBound n t := by
  obtain ⟨m, hm⟩ : ∃ m, m + t = n := ⟨n - t, Nat.sub_add_cancel hn⟩
  subst hm
  have hsub : (sidConfusabilityGraph (m + t) t).neighborFinset π ⊆
      (sidDescendantsExact t π).biUnion fun y ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin (m + t)) ↦ y ∈ sidDescendantsExact t σ := by
    intro σ hσ
    obtain ⟨y, hyπ, hyσ⟩ := Finset.not_disjoint_iff.mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨y, hyπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyσ⟩⟩
  have hpar : ∀ y ∈ sidDescendantsExact t π,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + t)) ↦ y ∈ sidDescendantsExact t σ).card ≤
        t.factorial * (m + t).choose t := by
    intro y hy
    obtain ⟨I, hI, rfl⟩ := mem_sidDescendantsExact_iff.mp hy
    have hlen : m = m + t - I.card := by omega
    let x : InjSeq (m + t) m :=
      ⟨fun k ↦ delSID I π (finCongr hlen k),
        (delSID_injective I π.injective).comp (finCongr hlen).injective⟩
    have hx : List.ofFn x.1 = delSIDList I π := by
      rw [delSIDList_def]
      exact List.ext_getElem (by simp [hI]) fun k _ _ ↦ by simp [x]
    have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + t)) ↦
          delSIDList I π ∈ sidDescendantsExact t σ) = sidParents m t x := by
      ext σ
      change (σ ∈ Finset.univ.filter _) ↔ (σ ∈ Finset.univ.filter _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]
    rw [hset, card_sidParents]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((sidConfusabilityGraph (m + t) t).neighborFinset π).card
      ≤ (sidDescendantsExact t π).card * (t.factorial * (m + t).choose t) :=
          mpCard_le_mul_of_cover hsub hpar
    _ ≤ (m + t).choose t * (t.factorial * (m + t).choose t) :=
          Nat.mul_le_mul_right _ (card_sidDescendantsExact_le t π)
    _ = baselineSIDDegreeBound (m + t) t := by rw [baselineSIDDegreeBound_def]; ring

/-- Maximum-degree bound $K_{n,t}^{\mathrm{PID},\mathrm{base}} = t! \binom{n}{t}^3$ for the
unconstrained PID confusability graph $G_{n,t}^{\mathrm{PID}}$ (`eq:direct-pid-degree`). -/
def baselinePIDDegreeBound (n t : ℕ) : ℕ :=
  t.factorial * (n.choose t) ^ 3

lemma baselinePIDDegreeBound_def (n t : ℕ) :
    baselinePIDDegreeBound n t = t.factorial * (n.choose t) ^ 3 := by rfl

/-- Polynomial upper bound $K_{n,t}^{\mathrm{PID},\mathrm{base}} \le t! n^{3t}$
(`eq:direct-pid-degree`). -/
theorem baselinePIDDegreeBound_le (n t : ℕ) :
    baselinePIDDegreeBound n t ≤ t.factorial * n ^ (3 * t) := by
  have hc : n.choose t ≤ n ^ t := mpChoose_le_pow_self n t
  calc baselinePIDDegreeBound n t
      = t.factorial * (n.choose t) ^ 3 := by rw [baselinePIDDegreeBound_def]
    _ ≤ t.factorial * (n ^ t) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 3)
    _ = t.factorial * n ^ (3 * t) := by rw [← pow_mul, mul_comm t 3]

/-- Every vertex of $G_{n,t}^{\mathrm{PID}}$ has degree at most
$K_{n,t}^{\mathrm{PID},\mathrm{base}} = t! \binom{n}{t}^3$ for $t \le n$
(`eq:direct-pid-degree`). -/
theorem pidConfusabilityGraph_degree_le_baseline {n t : ℕ} (hn : t ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (pidConfusabilityGraph n t).degree π ≤ baselinePIDDegreeBound n t := by
  obtain ⟨m, hm⟩ : ∃ m, m + t = n := ⟨n - t, Nat.sub_add_cancel hn⟩
  subst hm
  have hsub : (pidConfusabilityGraph (m + t) t).neighborFinset π ⊆
      (pidDescendantsExact t π).biUnion fun τ ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin (m + t)) ↦ τ ∈ pidDescendantsExact t σ := by
    intro σ hσ
    obtain ⟨τ, hτπ, hτσ⟩ := Finset.not_disjoint_iff.mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨τ, hτπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτσ⟩⟩
  have hpar : ∀ τ ∈ pidDescendantsExact t π,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + t)) ↦ τ ∈ pidDescendantsExact t σ).card ≤
        t.factorial * ((m + t).choose t) ^ 2 := by
    intro τ _
    let τ₀ : Equiv.Perm (Fin m) := (finCongr (Nat.add_sub_cancel m t)).permCongr τ
    have hτ₀ : (finCongr (Nat.add_sub_cancel m t).symm).permCongr τ₀ = τ := by ext i; simp [τ₀]
    have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + t)) ↦
          τ ∈ pidDescendantsExact t σ) = pidParents m t τ₀ := by
      ext σ
      change (σ ∈ Finset.univ.filter _) ↔ (σ ∈ Finset.univ.filter _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτ₀]
    rw [hset]
    exact card_pidParents_le m t τ₀
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((pidConfusabilityGraph (m + t) t).neighborFinset π).card
      ≤ (pidDescendantsExact t π).card * (t.factorial * ((m + t).choose t) ^ 2) :=
          mpCard_le_mul_of_cover hsub hpar
    _ ≤ (m + t).choose t * (t.factorial * ((m + t).choose t) ^ 2) :=
          Nat.mul_le_mul_right _ (card_pidDescendantsExact_le t π)
    _ = baselinePIDDegreeBound (m + t) t := by rw [baselinePIDDegreeBound_def]; ring

/-- Degree parameter $K = \max\{n, K_{n,t}^{\mathrm{SID},\mathrm{base}}\}$ for direct two-stage SID
fingerprinting. -/
def baselineSIDK (n t : ℕ) : ℕ :=
  max n (baselineSIDDegreeBound n t)

lemma baselineSIDK_def (n t : ℕ) :
    baselineSIDK n t = max n (baselineSIDDegreeBound n t) := by rfl

/-- Direct two-stage local fingerprinting inner SID syndrome
$\kappa_{n,t}^{\mathrm{SID},\mathrm{base}}$ applied to $G_{n,t}^{\mathrm{SID}}$ from `lehmerRank`
(`subsec:direct-baselines`). -/
def baselineInnerSIDSyndrome (n t : ℕ) (π : Equiv.Perm (Fin n)) :
    ZMod (twoStageQ1 (baselineSIDK n t)) × ZMod (twoStageQ1 (baselineSIDK n t)) :=
  twoStageFingerprintColor (sidConfusabilityGraph n t) lehmerRank n (baselineSIDK n t) π

lemma baselineInnerSIDSyndrome_def (n t : ℕ) (π : Equiv.Perm (Fin n)) :
    baselineInnerSIDSyndrome n t π =
      twoStageFingerprintColor (sidConfusabilityGraph n t) lehmerRank n (baselineSIDK n t) π := by
  rfl

/-- Ambient cardinality $M_{n,t}^{\mathrm{SID},\mathrm{base}}$ of `baselineInnerSIDSyndrome`. -/
def baselineSIDSpaceCard (n t : ℕ) : ℕ :=
  (twoStageQ1 (baselineSIDK n t)) ^ 2

lemma baselineSIDSpaceCard_def (n t : ℕ) :
    baselineSIDSpaceCard n t = (twoStageQ1 (baselineSIDK n t)) ^ 2 := by rfl

/-- Exact cardinality of the codomain of `baselineInnerSIDSyndrome`. -/
theorem card_baselineInnerSIDCodomain (n t : ℕ) :
    Fintype.card (ZMod (twoStageQ1 (baselineSIDK n t)) ×
        ZMod (twoStageQ1 (baselineSIDK n t))) = baselineSIDSpaceCard n t := by
  rw [Fintype.card_prod, ZMod.card, baselineSIDSpaceCard_def, sq]

/-- Every fiber of `baselineInnerSIDSyndrome n t` corrects up to $t$ SIDs for $1 \le n$ and
$t \le n$ (`subsec:direct-baselines`). -/
theorem baselineInnerSIDSyndrome_fiber_isSIDCode {n t : ℕ} (hn1 : 1 ≤ n) (htn : t ≤ n)
    (c : ZMod (twoStageQ1 (baselineSIDK n t)) × ZMod (twoStageQ1 (baselineSIDK n t))) :
    IsSIDCode t (Finset.univ.filter fun π ↦ baselineInnerSIDSyndrome n t π = c) := by
  rw [isSIDCode_iff_isIndepSet htn]
  intro π hπ σ hσ _ hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    baselineInnerSIDSyndrome_def] at hπ hσ
  have hKle : n ≤ baselineSIDK n t := by rw [baselineSIDK_def]; exact le_max_left _ _
  have hdeg : ∀ x, (sidConfusabilityGraph n t).degree x ≤ baselineSIDK n t := fun x ↦ by
    rw [baselineSIDK_def]
    exact (sidConfusabilityGraph_degree_le_baseline htn x).trans (le_max_right _ _)
  exact twoStageFingerprintColor_proper (sidConfusabilityGraph n t) hn1 hKle le_rfl hdeg
    (fun x y hxy hr ↦ hxy.1 (lehmerRank_injective n hr)) π σ hadj (hπ.trans hσ.symm)

/-- Range bound $M_{n,t}^{\mathrm{SID},\mathrm{base}} < 64 (t!)^2 n^{4t}$ ($O_t(n^{4t})$) for
$1 \le t$ and $1 \le n$ (`subsec:direct-baselines`). -/
theorem baselineSIDSpaceCard_lt {n t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    baselineSIDSpaceCard n t < 64 * (t.factorial) ^ 2 * n ^ (4 * t) := by
  have hKle : baselineSIDK n t ≤ t.factorial * n ^ (2 * t) := by
    rw [baselineSIDK_def]
    exact max_le ((le_self_pow₀ hn (by omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t))) (baselineSIDDegreeBound_le n t)
  rw [baselineSIDSpaceCard_def]
  calc (twoStageQ1 (baselineSIDK n t)) ^ 2
      < 64 * (baselineSIDK n t) ^ 2 :=
        twoStageQ1_sq_lt (le_trans hn (by rw [baselineSIDK_def]; exact le_max_left _ _))
    _ ≤ 64 * (t.factorial * n ^ (2 * t)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKle 2)
    _ = 64 * (t.factorial) ^ 2 * n ^ (4 * t) := by
          rw [mul_pow, ← pow_mul]; ring_nf

/-- Integer index of `baselineInnerSIDSyndrome n t π` in `Fin (baselineSIDSpaceCard n t)`. -/
def baselineSIDIdx (n t : ℕ) (π : Equiv.Perm (Fin n)) : Fin (baselineSIDSpaceCard n t) :=
  let p := zmodPairFin (twoStageQ1 (baselineSIDK n t)) (baselineInnerSIDSyndrome n t π)
  ⟨p.val, p.isLt.trans_eq (baselineSIDSpaceCard_def n t).symm⟩

lemma baselineSIDIdx_eq_iff (n t : ℕ) (μ ν : Equiv.Perm (Fin n)) :
    baselineSIDIdx n t μ = baselineSIDIdx n t ν ↔
      baselineInnerSIDSyndrome n t μ = baselineInnerSIDSyndrome n t ν := by
  exact ⟨fun h ↦ zmodPairFin_injective _ (Fin.ext (congrArg Fin.val h)),
    fun h ↦ Fin.ext (congrArg (fun x ↦ (zmodPairFin _ x).val) h)⟩

/-- Baseline SID marker count $r = 5t + 1$ (`subsec:direct-baselines`, `tab:comparison-general`). -/
def baselineSIDMarkers (t : ℕ) : ℕ :=
  5 * t + 1

lemma baselineSIDMarkers_def (t : ℕ) : baselineSIDMarkers t = 5 * t + 1 := by rfl

/-- Baseline full-systematic $t$-SID encoder $\mathrm{Enc}_{n,t}^{\mathrm{SID},\mathrm{base}}$
with $5t + 1$ markers (`subsec:direct-baselines`). -/
noncomputable def baselineSystematicSIDEnc (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + (5 * t + 1))) :=
  compilerEnc n (5 * t + 1) t (baselineSIDIdx n t) μ

lemma baselineSystematicSIDEnc_def (n t : ℕ) :
    baselineSystematicSIDEnc n t = compilerEnc n (5 * t + 1) t (baselineSIDIdx n t) := by rfl

/-- Baseline full-systematic $t$-SID codebook on $\mathcal{S}_{n + 5t + 1}$. -/
noncomputable def baselineSystematicSIDCode (n t : ℕ) :
    Finset (Equiv.Perm (Fin (n + (5 * t + 1)))) :=
  compilerCode n (5 * t + 1) t (baselineSIDIdx n t)

lemma baselineSystematicSIDCode_def (n t : ℕ) :
    baselineSystematicSIDCode n t = compilerCode n (5 * t + 1) t (baselineSIDIdx n t) := by rfl

/-- Explicit decoder for `baselineSystematicSIDEnc`. -/
noncomputable def baselineSystematicSIDDec (n t : ℕ) (y : List (Fin (n + (5 * t + 1)))) :
    Option (Equiv.Perm (Fin n)) :=
  compilerSIDDec n (5 * t + 1) t (baselineSIDIdx n t) y

lemma baselineSystematicSIDDec_def (n t : ℕ) (y : List (Fin (n + (5 * t + 1)))) :
    baselineSystematicSIDDec n t y = compilerSIDDec n (5 * t + 1) t (baselineSIDIdx n t) y := by
  rfl

/-- Threshold ensuring $M_{n,t}^{\mathrm{SID},\mathrm{base}} \le |\mathcal{A}_{n,5t+1,t}|$ and
$t \le n$. -/
def baselineSIDThreshold (t : ℕ) : ℕ :=
  max (max 1 t) (compilerThreshold (5 * t + 1) t (64 * (t.factorial) ^ 2))

lemma baselineSIDThreshold_def (t : ℕ) :
    baselineSIDThreshold t =
      max (max 1 t) (compilerThreshold (5 * t + 1) t (64 * (t.factorial) ^ 2)) := by rfl

/-- **Baseline Full-Systematic $t$-SID Code** (`subsec:direct-baselines`):
for $t \ge 1$ and $n \ge \mathrm{baselineSIDThreshold}(t)$, `baselineSystematicSIDEnc n t` is
full-systematic, `baselineSystematicSIDCode n t` corrects up to $t$ SIDs with exact decoding via
`baselineSystematicSIDDec`, and achieves redundancy $(5t + 1)\log_2 n + O_t(1)$. -/
theorem baseline_systematic_sid {t : ℕ} (ht : 1 ≤ t) :
    ∀ n, baselineSIDThreshold t ≤ n →
      IsFullSystematic (baselineSystematicSIDEnc n t) ∧
      IsSIDCode t (baselineSystematicSIDCode n t) ∧
      (∀ (μ : Equiv.Perm (Fin n)) (y : List (Fin (n + (5 * t + 1)))),
        y ∈ sidDescendantsLe t (baselineSystematicSIDEnc n t μ) →
          baselineSystematicSIDDec n t y = some μ) ∧
      |codeRedundancy (n + (5 * t + 1)) (baselineSystematicSIDCode n t) -
        ((5 * t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤
        compilerRedundancyConst (5 * t + 1) := by
  have hfib : ∀ n, max 1 t ≤ n → ∀ j : Fin (baselineSIDSpaceCard n t),
      IsSIDCode t (Finset.univ.filter fun μ ↦ baselineSIDIdx n t μ = j) := fun n hn j ↦
    (isPermDelCode_sid t _).mp <|
      isPermDelCode_fiber_of_eq_iff .sid (baselineInnerSIDSyndrome n t) (baselineSIDIdx n t)
        (baselineSIDIdx_eq_iff n t)
        (fun c ↦ (isPermDelCode_sid t _).mpr <|
          baselineInnerSIDSyndrome_fiber_isSIDCode (le_trans (le_max_left 1 t) hn)
            (le_trans (le_max_right 1 t) hn) c) j
  have hcomp := systematic_outer_compiler .sid (r := 5 * t + 1) (t := t) (a := 4 * t)
    (c := 64 * (t.factorial) ^ 2) (N_in := max 1 t) (by omega) (by omega)
    (fun n ↦ baselineSIDIdx n t)
    (fun n hn ↦ (baselineSIDSpaceCard_lt ht (le_trans (le_max_left 1 t) hn)).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)))
    (fun n hn j ↦ (isPermDelCode_sid t _).mpr (hfib n hn j))
  intro n hn
  rw [baselineSIDThreshold_def] at hn
  have hn_in : max 1 t ≤ n := le_trans (le_max_left _ _) hn
  have hmax : max (max 1 (max 1 t)) (compilerThreshold (5 * t + 1) t (64 * (t.factorial) ^ 2)) ≤
      n := max_le (max_le (le_trans (le_max_left 1 t) hn_in) hn_in) (le_trans (le_max_right _ _) hn)
  obtain ⟨hcap, hsys, hcode, hred⟩ := hcomp n hmax
  rw [isPermDelCode_sid] at hcode
  rw [baselineSystematicSIDEnc_def, baselineSystematicSIDCode_def]
  exact ⟨hsys, hcode,
    fun μ y hy ↦ by
      rw [baselineSystematicSIDDec_def]
      exact compilerSIDDec_eq_some (by omega) hcap (baselineSIDIdx n t) (hfib n hn_in) μ hy,
    hred⟩

/-- Degree parameter $K = \max\{n, K_{n,t}^{\mathrm{PID},\mathrm{base}}\}$ for direct two-stage PID
fingerprinting. -/
def baselinePIDK (n t : ℕ) : ℕ :=
  max n (baselinePIDDegreeBound n t)

lemma baselinePIDK_def (n t : ℕ) :
    baselinePIDK n t = max n (baselinePIDDegreeBound n t) := by rfl

/-- Direct two-stage local fingerprinting inner PID syndrome
$\kappa_{n,t}^{\mathrm{PID},\mathrm{base}}$ applied to $G_{n,t}^{\mathrm{PID}}$ from `lehmerRank`
(`subsec:direct-baselines`). -/
def baselineInnerPIDSyndrome (n t : ℕ) (π : Equiv.Perm (Fin n)) :
    ZMod (twoStageQ1 (baselinePIDK n t)) × ZMod (twoStageQ1 (baselinePIDK n t)) :=
  twoStageFingerprintColor (pidConfusabilityGraph n t) lehmerRank n (baselinePIDK n t) π

lemma baselineInnerPIDSyndrome_def (n t : ℕ) (π : Equiv.Perm (Fin n)) :
    baselineInnerPIDSyndrome n t π =
      twoStageFingerprintColor (pidConfusabilityGraph n t) lehmerRank n (baselinePIDK n t) π := by
  rfl

/-- Ambient cardinality $M_{n,t}^{\mathrm{PID},\mathrm{base}}$ of `baselineInnerPIDSyndrome`. -/
def baselinePIDSpaceCard (n t : ℕ) : ℕ :=
  (twoStageQ1 (baselinePIDK n t)) ^ 2

lemma baselinePIDSpaceCard_def (n t : ℕ) :
    baselinePIDSpaceCard n t = (twoStageQ1 (baselinePIDK n t)) ^ 2 := by rfl

/-- Exact cardinality of the codomain of `baselineInnerPIDSyndrome`. -/
theorem card_baselineInnerPIDCodomain (n t : ℕ) :
    Fintype.card (ZMod (twoStageQ1 (baselinePIDK n t)) ×
        ZMod (twoStageQ1 (baselinePIDK n t))) = baselinePIDSpaceCard n t := by
  rw [Fintype.card_prod, ZMod.card, baselinePIDSpaceCard_def, sq]

/-- Every fiber of `baselineInnerPIDSyndrome n t` corrects up to $t$ PIDs for $1 \le n$ and
$t \le n$ (`subsec:direct-baselines`). -/
theorem baselineInnerPIDSyndrome_fiber_isPIDCode {n t : ℕ} (hn1 : 1 ≤ n) (htn : t ≤ n)
    (c : ZMod (twoStageQ1 (baselinePIDK n t)) × ZMod (twoStageQ1 (baselinePIDK n t))) :
    IsPIDCode t (Finset.univ.filter fun π ↦ baselineInnerPIDSyndrome n t π = c) := by
  rw [isPIDCode_iff_isIndepSet htn]
  intro π hπ σ hσ _ hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    baselineInnerPIDSyndrome_def] at hπ hσ
  have hKle : n ≤ baselinePIDK n t := by rw [baselinePIDK_def]; exact le_max_left _ _
  have hdeg : ∀ x, (pidConfusabilityGraph n t).degree x ≤ baselinePIDK n t := fun x ↦ by
    rw [baselinePIDK_def]
    exact (pidConfusabilityGraph_degree_le_baseline htn x).trans (le_max_right _ _)
  exact twoStageFingerprintColor_proper (pidConfusabilityGraph n t) hn1 hKle le_rfl hdeg
    (fun x y hxy hr ↦ hxy.1 (lehmerRank_injective n hr)) π σ hadj (hπ.trans hσ.symm)

/-- Range bound $M_{n,t}^{\mathrm{PID},\mathrm{base}} < 64 (t!)^2 n^{6t}$ ($O_t(n^{6t})$) for
$1 \le t$ and $1 \le n$ (`subsec:direct-baselines`). -/
theorem baselinePIDSpaceCard_lt {n t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    baselinePIDSpaceCard n t < 64 * (t.factorial) ^ 2 * n ^ (6 * t) := by
  have hKle : baselinePIDK n t ≤ t.factorial * n ^ (3 * t) := by
    rw [baselinePIDK_def]
    exact max_le ((le_self_pow₀ hn (by omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t))) (baselinePIDDegreeBound_le n t)
  rw [baselinePIDSpaceCard_def]
  calc (twoStageQ1 (baselinePIDK n t)) ^ 2
      < 64 * (baselinePIDK n t) ^ 2 :=
        twoStageQ1_sq_lt (le_trans hn (by rw [baselinePIDK_def]; exact le_max_left _ _))
    _ ≤ 64 * (t.factorial * n ^ (3 * t)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKle 2)
    _ = 64 * (t.factorial) ^ 2 * n ^ (6 * t) := by
          rw [mul_pow, ← pow_mul]; ring_nf

/-- Integer index of `baselineInnerPIDSyndrome n t π` in `Fin (baselinePIDSpaceCard n t)`. -/
def baselinePIDIdx (n t : ℕ) (π : Equiv.Perm (Fin n)) : Fin (baselinePIDSpaceCard n t) :=
  let p := zmodPairFin (twoStageQ1 (baselinePIDK n t)) (baselineInnerPIDSyndrome n t π)
  ⟨p.val, p.isLt.trans_eq (baselinePIDSpaceCard_def n t).symm⟩

lemma baselinePIDIdx_eq_iff (n t : ℕ) (μ ν : Equiv.Perm (Fin n)) :
    baselinePIDIdx n t μ = baselinePIDIdx n t ν ↔
      baselineInnerPIDSyndrome n t μ = baselineInnerPIDSyndrome n t ν := by
  exact ⟨fun h ↦ zmodPairFin_injective _ (Fin.ext (congrArg Fin.val h)),
    fun h ↦ Fin.ext (congrArg (fun x ↦ (zmodPairFin _ x).val) h)⟩

/-- Baseline PID marker count $r = 7t + 1$ (`subsec:direct-baselines`, `tab:comparison-general`). -/
def baselinePIDMarkers (t : ℕ) : ℕ :=
  7 * t + 1

lemma baselinePIDMarkers_def (t : ℕ) : baselinePIDMarkers t = 7 * t + 1 := by rfl

/-- Baseline full-systematic $t$-PID encoder $\mathrm{Enc}_{n,t}^{\mathrm{PID},\mathrm{base}}$
with $7t + 1$ markers (`subsec:direct-baselines`). -/
noncomputable def baselineSystematicPIDEnc (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + (7 * t + 1))) :=
  compilerEnc n (7 * t + 1) t (baselinePIDIdx n t) μ

lemma baselineSystematicPIDEnc_def (n t : ℕ) :
    baselineSystematicPIDEnc n t = compilerEnc n (7 * t + 1) t (baselinePIDIdx n t) := by rfl

/-- Baseline full-systematic $t$-PID codebook on $\mathcal{S}_{n + 7t + 1}$. -/
noncomputable def baselineSystematicPIDCode (n t : ℕ) :
    Finset (Equiv.Perm (Fin (n + (7 * t + 1)))) :=
  compilerCode n (7 * t + 1) t (baselinePIDIdx n t)

lemma baselineSystematicPIDCode_def (n t : ℕ) :
    baselineSystematicPIDCode n t = compilerCode n (7 * t + 1) t (baselinePIDIdx n t) := by rfl

/-- Explicit decoder for `baselineSystematicPIDEnc`. -/
noncomputable def baselineSystematicPIDDec (n t d : ℕ)
    (y : Equiv.Perm (Fin (n + (7 * t + 1) - d))) : Option (Equiv.Perm (Fin n)) :=
  compilerPIDDec n (7 * t + 1) t d (baselinePIDIdx n t) y

lemma baselineSystematicPIDDec_def (n t d : ℕ)
    (y : Equiv.Perm (Fin (n + (7 * t + 1) - d))) :
    baselineSystematicPIDDec n t d y =
      compilerPIDDec n (7 * t + 1) t d (baselinePIDIdx n t) y := by rfl

/-- Threshold ensuring $M_{n,t}^{\mathrm{PID},\mathrm{base}} \le |\mathcal{A}_{n,7t+1,t}|$ and
$t \le n$. -/
def baselinePIDThreshold (t : ℕ) : ℕ :=
  max (max 1 t) (compilerThreshold (7 * t + 1) t (64 * (t.factorial) ^ 2))

lemma baselinePIDThreshold_def (t : ℕ) :
    baselinePIDThreshold t =
      max (max 1 t) (compilerThreshold (7 * t + 1) t (64 * (t.factorial) ^ 2)) := by rfl

/-- **Baseline Full-Systematic $t$-PID Code** (`subsec:direct-baselines`):
for $t \ge 1$ and $n \ge \mathrm{baselinePIDThreshold}(t)$, `baselineSystematicPIDEnc n t` is
full-systematic, `baselineSystematicPIDCode n t` corrects up to $t$ PIDs with exact decoding via
`baselineSystematicPIDDec`, and achieves redundancy $(7t + 1)\log_2 n + O_t(1)$. -/
theorem baseline_systematic_pid {t : ℕ} (ht : 1 ≤ t) :
    ∀ n, baselinePIDThreshold t ≤ n →
      IsFullSystematic (baselineSystematicPIDEnc n t) ∧
      IsPIDCode t (baselineSystematicPIDCode n t) ∧
      (∀ d ≤ t, ∀ (μ : Equiv.Perm (Fin n)) (y : Equiv.Perm (Fin (n + (7 * t + 1) - d))),
        y ∈ pidDescendantsExact d (baselineSystematicPIDEnc n t μ) →
          baselineSystematicPIDDec n t d y = some μ) ∧
      |codeRedundancy (n + (7 * t + 1)) (baselineSystematicPIDCode n t) -
        ((7 * t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤
        compilerRedundancyConst (7 * t + 1) := by
  have hfib : ∀ n, max 1 t ≤ n → ∀ j : Fin (baselinePIDSpaceCard n t),
      IsPIDCode t (Finset.univ.filter fun μ ↦ baselinePIDIdx n t μ = j) := fun n hn j ↦
    (isPermDelCode_pid t _).mp <|
      isPermDelCode_fiber_of_eq_iff .pid (baselineInnerPIDSyndrome n t) (baselinePIDIdx n t)
        (baselinePIDIdx_eq_iff n t)
        (fun c ↦ (isPermDelCode_pid t _).mpr <|
          baselineInnerPIDSyndrome_fiber_isPIDCode (le_trans (le_max_left 1 t) hn)
            (le_trans (le_max_right 1 t) hn) c) j
  have hcomp := systematic_outer_compiler .pid (r := 7 * t + 1) (t := t) (a := 6 * t)
    (c := 64 * (t.factorial) ^ 2) (N_in := max 1 t) (by omega) (by omega)
    (fun n ↦ baselinePIDIdx n t)
    (fun n hn ↦ (baselinePIDSpaceCard_lt ht (le_trans (le_max_left 1 t) hn)).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)))
    (fun n hn j ↦ (isPermDelCode_pid t _).mpr (hfib n hn j))
  intro n hn
  rw [baselinePIDThreshold_def] at hn
  have hn_in : max 1 t ≤ n := le_trans (le_max_left _ _) hn
  have hmax : max (max 1 (max 1 t)) (compilerThreshold (7 * t + 1) t (64 * (t.factorial) ^ 2)) ≤
      n := max_le (max_le (le_trans (le_max_left 1 t) hn_in) hn_in) (le_trans (le_max_right _ _) hn)
  obtain ⟨hcap, hsys, hcode, hred⟩ := hcomp n hmax
  rw [isPermDelCode_pid] at hcode
  rw [baselineSystematicPIDEnc_def, baselineSystematicPIDCode_def]
  exact ⟨hsys, hcode,
    fun d hd μ y hy ↦ by
      rw [baselineSystematicPIDDec_def]
      exact compilerPIDDec_eq_some (by omega) hd hcap (baselinePIDIdx n t) (hfib n hn_in) μ hy,
    hred⟩

/-! ### 2. Impact of Inner Structure and Redundancy Comparisons
(`subsec:inner-impact`, `tab:comparison-general`, `subsec:comparison-advantages`) -/

/-- **Inner Structural Gains and Compiler Marker Selection** (`subsec:inner-impact`,
`tab:comparison-general`): for every $t \ge 1$, the minimal compiler marker formula
$\max\{2t, a_{\mathrm{in}} + t + 1\}$ evaluates to $5t + 1$ vs. $4t$ for SIDs ($a_{\mathrm{in}} =
4t$ vs. $3t - 1$) and $7t + 1$ vs. $7t - 1$ for PIDs ($a_{\mathrm{in}} = 6t$ vs. $6t - 2$), while
the $\nu_n$ decomposition lowers the PID confusability degree bound from $K_{n,t}^{\mathrm{PID},
\mathrm{base}}$ to $K_{n,t} \le K_{n,t}^{\mathrm{PID},\mathrm{base}}$. -/
theorem comparison_inner_structure_gains {t : ℕ} (ht : 1 ≤ t) :
    compilerMinMarkers t (4 * t) = baselineSIDMarkers t ∧
    compilerMinMarkers t (3 * t - 1) = sidMarkers t ∧
    compilerMinMarkers t (6 * t) = baselinePIDMarkers t ∧
    compilerMinMarkers t (6 * t - 2) = pidMarkers t ∧
    ∀ n : ℕ, residualDegreeBound n t ≤ baselinePIDDegreeBound n t := by
  refine ⟨by rw [compilerMinMarkers_def, baselineSIDMarkers_def]; omega,
    by rw [compilerMinMarkers_def, sidMarkers_def]; omega,
    by rw [compilerMinMarkers_def, baselinePIDMarkers_def]; omega,
    by rw [compilerMinMarkers_def, pidMarkers_def]; omega, fun n ↦ ?_⟩
  by_cases htn : t ≤ n
  · have hch : (n - 1).choose (t - 1) ≤ n.choose t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
    have hfac : (t - 1).factorial ≤ t.factorial :=
      Nat.factorial_le (Nat.sub_le t 1)
    calc residualDegreeBound n t
        = n.choose t * (((n - 1).choose (t - 1)) ^ 2 * (t - 1).factorial) := rfl
      _ ≤ n.choose t * ((n.choose t) ^ 2 * t.factorial) := by gcongr
      _ = baselinePIDDegreeBound n t := by rw [baselinePIDDegreeBound_def]; ring
  · have h0 : n.choose t = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge htn)
    have hr0 : residualDegreeBound n t = 0 := by
      change n.choose t * residualParentBound n t = 0
      rw [h0, zero_mul]
    rw [hr0]
    exact Nat.zero_le _

/-- **Quantitative Redundancy Comparison** (`tab:comparison-general`, `subsec:inner-impact`,
`subsec:comparison-advantages`):
for every $t \ge 1$, compared against the direct graph-coloring baselines:
1. The proposed SID code saves $(5t + 1) - 4t = t + 1$ markers, reducing systematic redundancy by
   $(t + 1)\log_2 n + O_t(1)$ bits;
2. The proposed PID code saves $(7t + 1) - (7t - 1) = 2$ markers, reducing systematic redundancy by
   $2 \log_2 n + O_t(1)$ bits. -/
theorem comparison_redundancy_savings {t : ℕ} (ht : 1 ≤ t) :
    (5 * t + 1) - sidMarkers t = t + 1 ∧
    (7 * t + 1) - pidMarkers t = 2 ∧
    ∃ N₀ : ℕ, ∃ C : ℝ, ∀ n, N₀ ≤ n →
      |(codeRedundancy (n + (5 * t + 1)) (baselineSystematicSIDCode n t) -
          codeRedundancy (n + 4 * t) (systematicSIDCode n t)) -
        ((t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤ C ∧
      |(codeRedundancy (n + (7 * t + 1)) (baselineSystematicPIDCode n t) -
          codeRedundancy (n + (7 * t - 1)) (systematicPIDCode n t)) -
        2 * Real.logb 2 (n : ℝ)| ≤ C := by
  refine ⟨by rw [sidMarkers_def]; omega, by rw [pidMarkers_def]; omega, ?_⟩
  obtain ⟨Csid, hCsid⟩ := systematicSIDCode_redundancy ht
  obtain ⟨Cpid, hCpid⟩ := systematicPIDCode_redundancy ht
  let N₀ := max (max (systematicSIDThreshold t) (baselineSIDThreshold t))
    (max (systematicPIDThreshold t) (baselinePIDThreshold t))
  let C := max (compilerRedundancyConst (5 * t + 1) + Csid)
    (compilerRedundancyConst (7 * t + 1) + Cpid)
  refine ⟨N₀, C, fun n hn ↦ ?_⟩
  have hns1 : systematicSIDThreshold t ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hns2 : baselineSIDThreshold t ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnp1 : systematicPIDThreshold t ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnp2 : baselinePIDThreshold t ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hbs := (baseline_systematic_sid ht n hns2).2.2.2
  have hps := hCsid n hns1
  have hbp := (baseline_systematic_pid ht n hnp2).2.2.2
  have hpp := hCpid n hnp1
  have hcast_sid : ((5 * t + 1 : ℕ) : ℝ) - ((4 * t : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hcast_pid : ((7 * t + 1 : ℕ) : ℝ) - ((7 * t - 1 : ℕ) : ℝ) = 2 := by
    have : 7 * t + 1 = (7 * t - 1) + 2 := by omega
    rw [this]; push_cast; ring
  constructor
  · have htri := (abs_sub
      (codeRedundancy (n + (5 * t + 1)) (baselineSystematicSIDCode n t) -
        ((5 * t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ))
      (codeRedundancy (n + 4 * t) (systematicSIDCode n t) -
        ((4 * t : ℕ) : ℝ) * Real.logb 2 (n : ℝ))).trans (add_le_add hbs hps)
    have heq : (codeRedundancy (n + (5 * t + 1)) (baselineSystematicSIDCode n t) -
          ((5 * t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) -
        (codeRedundancy (n + 4 * t) (systematicSIDCode n t) -
          ((4 * t : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) =
        (codeRedundancy (n + (5 * t + 1)) (baselineSystematicSIDCode n t) -
          codeRedundancy (n + 4 * t) (systematicSIDCode n t)) -
        ((t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [← hcast_sid]; ring
    rw [heq] at htri
    exact htri.trans (le_max_left _ _)
  · have htri := (abs_sub
      (codeRedundancy (n + (7 * t + 1)) (baselineSystematicPIDCode n t) -
        ((7 * t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ))
      (codeRedundancy (n + (7 * t - 1)) (systematicPIDCode n t) -
        ((7 * t - 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ))).trans (add_le_add hbp hpp)
    have heq : (codeRedundancy (n + (7 * t + 1)) (baselineSystematicPIDCode n t) -
          ((7 * t + 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) -
        (codeRedundancy (n + (7 * t - 1)) (systematicPIDCode n t) -
          ((7 * t - 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) =
        (codeRedundancy (n + (7 * t + 1)) (baselineSystematicPIDCode n t) -
          codeRedundancy (n + (7 * t - 1)) (systematicPIDCode n t)) -
        2 * Real.logb 2 (n : ℝ) := by
      rw [← hcast_pid]; ring
    rw [heq] at htri
    exact htri.trans (le_max_right _ _)

/-- **Two-Deletion Numerical Comparison** (`subsec:comparison-advantages`,
`tab:comparison-general`):
at $t = 2$, the direct fingerprinting baselines require $11$ markers ($11 \log_2 n + O(1)$ bits)
for SIDs and $15$ markers ($15 \log_2 n + O(1)$ bits) for PIDs, whereas the proposed codes achieve
$8$ markers ($8 \log_2 n + O(1)$ bits) for SIDs and $13$ markers ($13 \log_2 n + O(1)$ bits) for
PIDs, eliminating $3$ and $2$ redundancy markers respectively. -/
theorem comparison_two_deletions :
    baselineSIDMarkers 2 = 11 ∧
    sidMarkers 2 = 8 ∧
    baselineSIDMarkers 2 - sidMarkers 2 = 3 ∧
    baselinePIDMarkers 2 = 15 ∧
    pidMarkers 2 = 13 ∧
    baselinePIDMarkers 2 - pidMarkers 2 = 2 ∧
    ∃ N₀ : ℕ, ∃ C : ℝ, ∀ n, N₀ ≤ n →
      |codeRedundancy (n + 11) (baselineSystematicSIDCode n 2) -
        11 * Real.logb 2 (n : ℝ)| ≤ C ∧
      |codeRedundancy (n + 8) (systematicSIDCode n 2) -
        8 * Real.logb 2 (n : ℝ)| ≤ C ∧
      |codeRedundancy (n + 15) (baselineSystematicPIDCode n 2) -
        15 * Real.logb 2 (n : ℝ)| ≤ C ∧
      |codeRedundancy (n + 13) (systematicPIDCode n 2) -
        13 * Real.logb 2 (n : ℝ)| ≤ C := by
  refine ⟨by rw [baselineSIDMarkers_def],
    by rw [sidMarkers_def],
    by rw [baselineSIDMarkers_def, sidMarkers_def],
    by rw [baselinePIDMarkers_def],
    by rw [pidMarkers_def],
    by rw [baselinePIDMarkers_def, pidMarkers_def], ?_⟩
  obtain ⟨Csid, hCsid⟩ := systematicSIDCode_redundancy (by decide : 1 ≤ 2)
  obtain ⟨Cpid, hCpid⟩ := systematicPIDCode_redundancy (by decide : 1 ≤ 2)
  refine ⟨max (max (systematicSIDThreshold 2) (baselineSIDThreshold 2))
      (max (systematicPIDThreshold 2) (baselinePIDThreshold 2)),
    max (max (compilerRedundancyConst 11) Csid) (max (compilerRedundancyConst 15) Cpid),
    fun n hn ↦ ?_⟩
  have h1 : |codeRedundancy (n + 11) (baselineSystematicSIDCode n 2) -
      11 * Real.logb 2 (n : ℝ)| ≤ compilerRedundancyConst 11 := by
    simpa using (baseline_systematic_sid (by decide : 1 ≤ 2) n
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))).2.2.2
  have h2 : |codeRedundancy (n + 8) (systematicSIDCode n 2) -
      8 * Real.logb 2 (n : ℝ)| ≤ Csid := by
    simpa using hCsid n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have h3 : |codeRedundancy (n + 15) (baselineSystematicPIDCode n 2) -
      15 * Real.logb 2 (n : ℝ)| ≤ compilerRedundancyConst 15 := by
    simpa using (baseline_systematic_pid (by decide : 1 ≤ 2) n
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))).2.2.2
  have h4 : |codeRedundancy (n + 13) (systematicPIDCode n 2) -
      13 * Real.logb 2 (n : ℝ)| ≤ Cpid := by
    simpa using hCpid n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  exact ⟨h1.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
    h2.trans (le_trans (le_max_right _ _) (le_max_left _ _)),
    h3.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    h4.trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩

/-! ### 3. Concrete Intended-Domain Sanity Checks -/

/-- Non-degenerate intended-domain check at $n = 4, t = 2$: verifies full-systematicity of the
single-deletion encoders on $\mathcal{S}_4$, single-deletion correction of the $\mathrm{VT}_4$ and
$\nu_4$ fibers on $\mathcal{S}_4$, and strict PID degree drop
$K_{4,2} = 54 < 432 = K_{4,2}^{\mathrm{PID},\mathrm{base}}$. -/
theorem comparison_intended_domain_four :
    IsFullSystematic (singleDelSIDEnc 4) ∧
    IsFullSystematic (singleDelPIDEnc 4) ∧
    IsSIDCode 1 (Finset.univ.filter fun μ : Equiv.Perm (Fin 4) ↦
      singleDelSIDIdx 4 μ = ⟨0, singleDelSIDSpaceCard_pos 4⟩) ∧
    IsPIDCode 1 (Finset.univ.filter fun μ : Equiv.Perm (Fin 4) ↦
      singleDelPIDIdx 4 μ = ⟨0, singleDelPIDSpaceCard_pos 4⟩) ∧
    residualDegreeBound 4 2 = 54 ∧
    baselinePIDDegreeBound 4 2 = 432 ∧
    residualDegreeBound 4 2 < baselinePIDDegreeBound 4 2 := by
  have hr : residualDegreeBound 4 2 = 54 := by decide
  have hb : baselinePIDDegreeBound 4 2 = 432 := by rw [baselinePIDDegreeBound_def]; decide
  refine ⟨by rw [singleDelSIDEnc_def]; exact isFullSystematic_compilerEnc 4 3 1 (singleDelSIDIdx 4),
    by rw [singleDelPIDEnc_def]; exact isFullSystematic_compilerEnc 4 4 1 (singleDelPIDIdx 4),
    singleDelSIDIdx_fiber_isSIDCode (by decide) ⟨0, singleDelSIDSpaceCard_pos 4⟩,
    singleDelPIDIdx_fiber_isPIDCode (by decide) ⟨0, singleDelPIDSpaceCard_pos 4⟩,
    hr, hb, by rw [hr, hb]; decide⟩

end Papers.arxiv_2609_37578
