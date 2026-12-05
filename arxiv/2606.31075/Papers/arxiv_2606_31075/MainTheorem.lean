module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Random partition
   for Tokushige's $r$-wise intersecting conjecture", arXiv:2606.31075 (v1),
   https://arxiv.org/abs/2606.31075v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31075.Collapse
public import Papers.arxiv_2606_31075.Subcritical

/-!
# Resolution of Tokushige's $r$-Wise Intersecting Conjecture

Completion of Wu and Feng's proof of Tokushige's $r$-wise intersecting conjecture
(`arXiv:2606.31075v1`, Section 1 and Section 4) on finite set families `Finset (Finset α)` and
ordered coordinate vectors on `Fin n`, proved under standard Lean axioms:

1. **Coordinate-free main theorem on `Fintype α`**: whenever $r \ge 3$, every coordinate satisfies
   $0 < p_i \le p_{\max} < 1$ with $0 < p_{\max}$, and at most $r$ coordinates satisfy
   $(r - 1) / r \le p_i$, every $r$-wise intersecting family $\mathcal{A} \subseteq
   \mathcal{P}(\alpha)$ obeys $\mu_{\mathbf{p}}(\mathcal{A}) \le p_{\max}$
   (`vecBiasedMeasure_le_of_card_ge_critical_le`), with equality if and only if
   $\mathcal{A} = \mathcal{S}_i$ for some coordinate $i$ with $p_i = p_{\max}$
   (`vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le`).
2. **Ordered `Fin n` formulations**: using the zero-padded probability sequence `padProb`
   ($p_k = 0$ for $k \ge n$), we derive the exact $1$-to-$1$ statement resolving Tokushige's
   conjecture under $p_{r+1} < (r - 1) / r$ (`vecBiasedMeasure_le_first_of_padProb_lt`,
   `vecBiasedMeasure_eq_first_iff_exists_starSet`) as well as Tokushige's 2022 theorem under
   $p_2 < (r - 1) / r$ (`tokushige_vecBiasedMeasure_le_first`,
   `tokushige_vecBiasedMeasure_eq_first_iff`).
3. **Intended-domain and hypothesis-sharpness witnesses**: concrete non-degenerate families on
   `Fin 5`, `Fin 4`, and `Fin 3` certifying the multi-supercritical regime beyond $p_2 < (r - 1)/r$
   (`exists_multi_supercritical_witness_fin_five`), sharpness of $p_{r+1} < (r - 1) / r$ for
   the upper bound (`exists_counterexample_supercritical_fourth_coord_fin_four`), and sharpness of
   $r \ge 3$ for star rigidity (`exists_non_starSet_equality_r_two_fin_three`).

## Main declarations

- `Papers.arxiv_2606_31075.vecBiasedMeasure_le_of_card_ge_critical_le`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le`
- `Papers.arxiv_2606_31075.padProb`, `Papers.arxiv_2606_31075.padProb_def`,
  `Papers.arxiv_2606_31075.padProb_of_lt`, `Papers.arxiv_2606_31075.padProb_of_le`,
  `Papers.arxiv_2606_31075.padProb_coe`, `Papers.arxiv_2606_31075.padProb_lt_iff_card_ge_le`
- `Papers.arxiv_2606_31075.vecBiasedMeasure_le_first_of_padProb_lt`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_eq_first_iff_exists_starSet`,
  `Papers.arxiv_2606_31075.tokushige_vecBiasedMeasure_le_first`,
  `Papers.arxiv_2606_31075.tokushige_vecBiasedMeasure_eq_first_iff`
- `Papers.arxiv_2606_31075.exists_multi_supercritical_witness_fin_five`,
  `Papers.arxiv_2606_31075.exists_counterexample_supercritical_fourth_coord_fin_four`,
  `Papers.arxiv_2606_31075.exists_non_starSet_equality_r_two_fin_three`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`):
- Section 1, Theorem 1.1 (`\label{T22}`, Tokushige 2022, lines 102–108):
  `tokushige_vecBiasedMeasure_le_first`, `tokushige_vecBiasedMeasure_eq_first_iff`.
- Section 1, Theorem 1.2 (`\label{M1}`, main theorem, lines 112–122):
  `padProb`, `padProb_lt_iff_card_ge_le`, `vecBiasedMeasure_le_first_of_padProb_lt`,
  `vecBiasedMeasure_eq_first_iff_exists_starSet`.
- Section 4, Proof of Theorem 1.2 (`\label{se4}`, Cases 1–3 and upset reduction, lines 538–618):
  `vecBiasedMeasure_le_of_card_ge_critical_le`,
  `vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

/-! ### 1. Coordinate-free main theorem on `Fintype α` -/

section CoordinateFreeMain

/-- **Coordinate-free non-uniform upper bound**: if $r \ge 3$, every coordinate probability
satisfies $0 < p_i \le p_{\max} < 1$ with $0 < p_{\max}$, and at most $r$ coordinates satisfy
$(r - 1) / r \le p_i$, then every $r$-wise intersecting family $\mathcal{A} \subseteq
\mathcal{P}(\alpha)$ satisfies $\mu_{\mathbf{p}}(\mathcal{A}) \le p_{\max}$. -/
theorem vecBiasedMeasure_le_of_card_ge_critical_le {α : Type*} [Fintype α] {r : ℕ} (hr : 3 ≤ r)
    {p : α → ℝ} {pMax : ℝ} (hp0 : ∀ i, 0 < p i) (hp_lt_one : pMax < 1) (hpMax : ∀ i, p i ≤ pMax)
    (hpMax_pos : 0 < pMax) (hcard : #(Finset.univ.filter fun i : α ↦ (r - 1 : ℝ) / r ≤ p i) ≤ r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 ≤ pMax := by
  classical
  have hr2 : 2 ≤ r := Nat.le_of_succ_le hr
  set pStar : ℝ := (r - 1 : ℝ) / r
  rcases lt_trichotomy pMax pStar with hLt | hEq | hGt
  · exact vecBiasedMeasure_le_of_forall_lt_critical_of_isRWiseIntersecting hr2 hp0 hpMax hLt
      hpMax_pos h𝒜
  · rw [hEq]
    exact vecBiasedMeasure_le_div_of_isRWiseIntersecting hr2 (fun i ↦ (hp0 i).le)
      (fun i ↦ (hpMax i).trans_eq hEq) h𝒜
  · have hp_Icc : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i ↦ ⟨(hp0 i).le, (hpMax i).trans hp_lt_one.le⟩
    let H : Finset α := Finset.univ.filter fun i : α ↦ pStar < p i
    have hH : #H ≤ r :=
      (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩).trans hcard
    have hTailLe : ∀ i ∉ H, p i ≤ pStar := fun i hi ↦ by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    calc vecBiasedMeasure p 𝒜
        ≤ vecBiasedMeasure p (upset 𝒜) := vecBiasedMeasure_le_upset hp_Icc 𝒜
      _ ≤ vecBiasedMeasure (sliceProbVec H pMax p) (upset 𝒜) :=
          vecBiasedMeasure_le_sliceProbVec_of_isUpperSet hp_Icc ⟨hpMax_pos.le, hp_lt_one.le⟩
            (fun i _ ↦ hpMax i) (isUpperSet_coe_upset 𝒜)
      _ ≤ pMax :=
          vecBiasedMeasure_sliceProbVec_le hr2 hH hGt hp_lt_one (fun i _ ↦ (hp0 i).le) hTailLe
            h𝒜.upset

/-- **Coordinate-free non-uniform star rigidity**: if $r \ge 3$, every coordinate probability
satisfies $0 < p_i \le p_{\max} < 1$ with $0 < p_{\max}$, and at most $r$ coordinates satisfy
$(r - 1) / r \le p_i$, then an $r$-wise intersecting family $\mathcal{A} \subseteq
\mathcal{P}(\alpha)$ achieves $\mu_{\mathbf{p}}(\mathcal{A}) = p_{\max}$ if and only if
$\mathcal{A} = \mathcal{S}_i$ for some coordinate $i \in \alpha$ with $p_i = p_{\max}$. -/
theorem vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le {α : Type*} [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 3 ≤ r) {p : α → ℝ} {pMax : ℝ} (hp0 : ∀ i, 0 < p i)
    (hp_lt_one : pMax < 1) (hpMax : ∀ i, p i ≤ pMax) (hpMax_pos : 0 < pMax)
    (hcard : #(Finset.univ.filter fun i : α ↦ (r - 1 : ℝ) / r ≤ p i) ≤ r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 = pMax ↔ ∃ i : α, p i = pMax ∧ 𝒜 = starSet i := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hr2 : 2 ≤ r := Nat.le_of_succ_le hr
    set pStar : ℝ := (r - 1 : ℝ) / r
    have hp_Ioo : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 :=
      fun i ↦ ⟨hp0 i, (hpMax i).trans_lt hp_lt_one⟩
    have hp_Icc : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i ↦ ⟨(hp_Ioo i).1.le, (hp_Ioo i).2.le⟩
    let 𝒜' : Finset (Finset α) := upset 𝒜
    have hup' : IsUpperSet (𝒜' : Set (Finset α)) := isUpperSet_coe_upset 𝒜
    have h𝒜' : IsRWiseIntersecting r 𝒜' := h𝒜.upset
    have hLeUp : vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure p 𝒜' := vecBiasedMeasure_le_upset hp_Icc 𝒜
    have hUpBound : vecBiasedMeasure p 𝒜' ≤ pMax :=
      vecBiasedMeasure_le_of_card_ge_critical_le hr hp0 hp_lt_one hpMax hpMax_pos hcard h𝒜'
    have hUpEq : vecBiasedMeasure p 𝒜' = pMax := by linarith
    have hStar' : ∃ i : α, p i = pMax ∧ 𝒜' = starSet i := by
      rcases lt_trichotomy pMax pStar with hLt | hEq | hGt
      · exact exists_eq_starSet_of_forall_lt_critical_eq hr2 hp0 hpMax hLt hpMax_pos hup' h𝒜' hUpEq
      · have hCritCard : #(Finset.univ.filter fun i : α ↦ p i = pStar) ≤ r :=
          (Finset.card_le_card fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((Finset.mem_filter.mp hi).2).symm.le⟩).trans
            hcard
        obtain ⟨i, hpi, hi⟩ := exists_eq_starSet_of_forall_le_critical_eq hr2 hp0
          (fun i ↦ (hpMax i).trans_eq hEq) hCritCard hup' h𝒜' (hUpEq.trans hEq)
        exact ⟨i, hpi.trans hEq.symm, hi⟩
      · let H : Finset α := Finset.univ.filter fun i : α ↦ pStar < p i
        have hH : #H ≤ r :=
          (Finset.card_le_card fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩).trans hcard
        have hTailLe : ∀ i ∉ H, p i ≤ pStar := fun i hi ↦ by
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact hi
        have hRaiseLe : vecBiasedMeasure p 𝒜' ≤ vecBiasedMeasure (sliceProbVec H pMax p) 𝒜' :=
          vecBiasedMeasure_le_sliceProbVec_of_isUpperSet hp_Icc ⟨hpMax_pos.le, hp_lt_one.le⟩
            (fun i _ ↦ hpMax i) hup'
        have hSliceLe : vecBiasedMeasure (sliceProbVec H pMax p) 𝒜' ≤ pMax :=
          vecBiasedMeasure_sliceProbVec_le hr2 hH hGt hp_lt_one (fun i _ ↦ (hp0 i).le) hTailLe h𝒜'
        have hSliceEq : vecBiasedMeasure (sliceProbVec H pMax p) 𝒜' = pMax := by linarith
        obtain ⟨j, _, hjSub⟩ := exists_mem_subset_starSet_of_vecBiasedMeasure_sliceProbVec_eq hr hH
          hGt hp_lt_one (fun i _ ↦ hp0 i) hTailLe hup' h𝒜' hSliceEq
        have hMonoStar : vecBiasedMeasure p 𝒜' ≤ vecBiasedMeasure p (starSet j) :=
          vecBiasedMeasure_mono hp_Icc hjSub
        rw [vecBiasedMeasure_starSet] at hMonoStar
        have hpj : p j = pMax := le_antisymm (hpMax j) (hUpEq ▸ hMonoStar)
        refine ⟨j, hpj, eq_of_subset_of_vecBiasedMeasure_eq hp_Ioo hjSub ?_⟩
        rw [hUpEq, vecBiasedMeasure_starSet, hpj]
    obtain ⟨i, hpi, hi'⟩ := hStar'
    have hSub : 𝒜 ⊆ starSet i := hi' ▸ subset_upset 𝒜
    refine ⟨i, hpi, eq_of_subset_of_vecBiasedMeasure_eq hp_Ioo hSub ?_⟩
    rw [heq, vecBiasedMeasure_starSet, hpi]
  · rintro ⟨i, hpi, rfl⟩
    rw [vecBiasedMeasure_starSet, hpi]

end CoordinateFreeMain

/-! ### 2. Ordered `Fin n` formulations (Wu–Feng and Tokushige) -/

section OrderedFinFormulations

/-- Zero-padded probability sequence extending $p : \mathrm{Fin}\,n \to \mathbb{R}$ by $0$ for
indices $k \ge n$. -/
def padProb {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then p ⟨k, hk⟩ else 0

/-- Definitional unfolding of `padProb`. -/
theorem padProb_def {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    padProb p k = if hk : k < n then p ⟨k, hk⟩ else 0 := by
  rfl

@[simp, grind =]
theorem padProb_of_lt {n : ℕ} (p : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    padProb p k = p ⟨k, hk⟩ := by
  simp [padProb_def, hk]

@[simp, grind =]
theorem padProb_of_le {n : ℕ} (p : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    padProb p k = 0 := by
  simp [padProb_def, not_lt.mpr hk]

/-- Evaluating `padProb p` at `i.1` for `i : Fin n` recovers `p i`. -/
@[grind =]
theorem padProb_coe {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    padProb p i.1 = p i := by
  simp

/-- For a non-increasing coordinate vector $p : \mathrm{Fin}\,n \to \mathbb{R}$ and threshold
$c > 0$, the zero-padded entry `padProb p r` is strictly below $c$ if and only if at most $r$
coordinates satisfy $c \le p_i$. -/
theorem padProb_lt_iff_card_ge_le {n r : ℕ} {p : Fin n → ℝ} (hp_anti : Antitone p) {c : ℝ}
    (hc : 0 < c) :
    padProb p r < c ↔ #(Finset.univ.filter fun i : Fin n ↦ c ≤ p i) ≤ r := by
  by_cases hrn : r < n
  · rw [padProb_of_lt p hrn]
    constructor
    · intro hlt
      have hSub :
          (Finset.univ.filter fun i : Fin n ↦ c ≤ p i) ⊆
            Finset.univ.filter fun i : Fin n ↦ i.1 < r := by
        intro i hi
        have hci : c ≤ p i := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hge
        have hle : (⟨r, hrn⟩ : Fin n) ≤ i := Nat.not_lt.mp hge
        linarith [hp_anti hle]
      have hCardLt : #(Finset.univ.filter fun i : Fin n ↦ i.1 < r) = r := by
        conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
        symm
        refine Finset.card_bij (fun (k : Fin r) _ ↦ (⟨k.1, k.2.trans hrn⟩ : Fin n))
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hSub).trans_eq hCardLt
    · intro hle
      by_contra hge
      have hcr : c ≤ p ⟨r, hrn⟩ := not_lt.mp hge
      let emb : Fin (r + 1) ↪ Fin n :=
        ⟨fun k ↦ ⟨k.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.2) hrn⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hImgSub :
          (Finset.univ : Finset (Fin (r + 1))).map emb ⊆
            Finset.univ.filter fun i : Fin n ↦ c ≤ p i := by
        intro i hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
        have hk_le : emb k ≤ ⟨r, hrn⟩ := Nat.le_of_lt_succ k.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr.trans (hp_anti hk_le)⟩
      have hCard := (Finset.card_le_card hImgSub).trans hle
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hCard
      omega
  · have hnr : n ≤ r := not_lt.mp hrn
    rw [padProb_of_le p hnr]
    exact ⟨fun _ ↦ (Finset.card_le_univ _).trans (by simpa [Fintype.card_fin] using hnr),
      fun _ ↦ hc⟩

/-- **Wu–Feng theorem (upper bound)**: let $n \ge 1$, $r \ge 3$, and
$1 > p_0 \ge \cdots \ge p_{n-1} > 0$ on `Fin n` with zero-padded entry
$\mathrm{padProb}\,p\,r < (r - 1) / r$. Then every $r$-wise intersecting family
$\mathcal{A} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) \le p_0$. -/
theorem vecBiasedMeasure_le_first_of_padProb_lt {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    {p : Fin n → ℝ} (hp_lt_one : p ⟨0, hn⟩ < 1) (hp_anti : Antitone p)
    (hp_pos : 0 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hp_sub : padProb p r < (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 ≤ p ⟨0, hn⟩ := by
  have hp0 : ∀ i : Fin n, 0 < p i := fun i ↦
    hp_pos.trans_le (hp_anti (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
      Nat.le_sub_one_of_lt i.2))
  have hpMax : ∀ i : Fin n, p i ≤ p ⟨0, hn⟩ := fun i ↦
    hp_anti (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1)
  have hc : (0 : ℝ) < (r - 1 : ℝ) / r := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    exact div_pos (by linarith) (by linarith)
  exact vecBiasedMeasure_le_of_card_ge_critical_le hr hp0 hp_lt_one hpMax (hp0 ⟨0, hn⟩)
    ((padProb_lt_iff_card_ge_le hp_anti hc).mp hp_sub) h𝒜

/-- **Wu–Feng theorem (equality characterization)**: let $n \ge 1$, $r \ge 3$, and
$1 > p_0 \ge \cdots \ge p_{n-1} > 0$ on `Fin n` with zero-padded entry
$\mathrm{padProb}\,p\,r < (r - 1) / r$. For an $r$-wise intersecting family
$\mathcal{A} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$, $\mu_{\mathbf{p}}(\mathcal{A}) = p_0$ holds
if and only if $\mathcal{A} = \mathcal{S}_i$ for some coordinate $i \in \mathrm{Fin}\,n$ with
$p_i = p_0$. -/
theorem vecBiasedMeasure_eq_first_iff_exists_starSet {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    {p : Fin n → ℝ} (hp_lt_one : p ⟨0, hn⟩ < 1) (hp_anti : Antitone p)
    (hp_pos : 0 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hp_sub : padProb p r < (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 = p ⟨0, hn⟩ ↔
      ∃ i : Fin n, p i = p ⟨0, hn⟩ ∧ 𝒜 = starSet i := by
  have hp0 : ∀ i : Fin n, 0 < p i := fun i ↦
    hp_pos.trans_le (hp_anti (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
      Nat.le_sub_one_of_lt i.2))
  have hpMax : ∀ i : Fin n, p i ≤ p ⟨0, hn⟩ := fun i ↦
    hp_anti (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1)
  have hc : (0 : ℝ) < (r - 1 : ℝ) / r := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    exact div_pos (by linarith) (by linarith)
  exact vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le hr hp0 hp_lt_one hpMax
    (hp0 ⟨0, hn⟩) ((padProb_lt_iff_card_ge_le hp_anti hc).mp hp_sub) h𝒜

private lemma padProb_lt_of_second_lt {n r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r) {p : Fin n → ℝ}
    (hp_anti : Antitone p) (hp_pos : 0 < p ⟨n - 1, by omega⟩)
    (hp2 : p ⟨1, hn⟩ < (r - 1 : ℝ) / r) :
    padProb p r < (r - 1 : ℝ) / r := by
  by_cases hrn : r < n
  · rw [padProb_of_lt p hrn]
    exact (hp_anti (show (⟨1, hn⟩ : Fin n) ≤ ⟨r, hrn⟩ by change 1 ≤ r; omega)).trans_lt hp2
  · rw [padProb_of_le p (not_lt.mp hrn)]
    have hp1_pos : 0 < p ⟨1, hn⟩ :=
      hp_pos.trans_le (hp_anti
        (show (⟨1, hn⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by change 1 ≤ n - 1; omega))
    exact hp1_pos.trans hp2

/-- **Tokushige's theorem (upper bound)**: let $n \ge 2$, $r \ge 3$, and
$1 > p_0 \ge \cdots \ge p_{n-1} > 0$ on `Fin n` with $p_1 < (r - 1) / r$. Then every $r$-wise
intersecting family $\mathcal{A} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) \le p_0$. -/
theorem tokushige_vecBiasedMeasure_le_first {n r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    {p : Fin n → ℝ} (hp_lt_one : p ⟨0, by omega⟩ < 1) (hp_anti : Antitone p)
    (hp_pos : 0 < p ⟨n - 1, by omega⟩) (hp2 : p ⟨1, hn⟩ < (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 ≤ p ⟨0, by omega⟩ :=
  vecBiasedMeasure_le_first_of_padProb_lt (Nat.one_le_of_lt hn) hr hp_lt_one hp_anti hp_pos
    (padProb_lt_of_second_lt hn hr hp_anti hp_pos hp2) h𝒜

/-- **Tokushige's theorem (equality characterization)**: let $n \ge 2$, $r \ge 3$, and
$1 > p_0 \ge \cdots \ge p_{n-1} > 0$ on `Fin n` with $p_1 < (r - 1) / r$. For an $r$-wise
intersecting family $\mathcal{A} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$,
$\mu_{\mathbf{p}}(\mathcal{A}) = p_0$ holds if and only if $\mathcal{A} = \mathcal{S}_i$ for some
coordinate $i \in \mathrm{Fin}\,n$ with $p_i = p_0$. -/
theorem tokushige_vecBiasedMeasure_eq_first_iff {n r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    {p : Fin n → ℝ} (hp_lt_one : p ⟨0, by omega⟩ < 1) (hp_anti : Antitone p)
    (hp_pos : 0 < p ⟨n - 1, by omega⟩) (hp2 : p ⟨1, hn⟩ < (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 = p ⟨0, by omega⟩ ↔
      ∃ i : Fin n, p i = p ⟨0, by omega⟩ ∧ 𝒜 = starSet i :=
  vecBiasedMeasure_eq_first_iff_exists_starSet (Nat.one_le_of_lt hn) hr hp_lt_one hp_anti hp_pos
    (padProb_lt_of_second_lt hn hr hp_anti hp_pos hp2) h𝒜

end OrderedFinFormulations

/-! ### 3. Concrete intended-domain and hypothesis-sharpness witnesses -/

section ConcreteWitnesses

private lemma isRWiseIntersecting_three_of_card_inter_ge_three {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : #S = 4) {𝒜 : Finset (Finset α)}
    (hMem : ∀ A ∈ 𝒜, 3 ≤ #(A ∩ S)) :
    IsRWiseIntersecting 3 𝒜 := by
  rw [isRWiseIntersecting_iff]
  intro A hA
  let D : Fin 3 → Finset α := fun k ↦ S \ (A k ∩ S)
  have hD_card : ∀ k : Fin 3, #(D k) ≤ 1 := fun k ↦ by
    have hSub : A k ∩ S ⊆ S := Finset.inter_subset_right
    have hGe := hMem (A k) (hA k)
    dsimp only [D]
    rw [Finset.card_sdiff_of_subset hSub]
    omega
  have hUnionLt : #(D 0 ∪ D 1 ∪ D 2) < #S := by
    have h1 := Finset.card_union_le (D 0 ∪ D 1) (D 2)
    have h2 := Finset.card_union_le (D 0) (D 1)
    have c0 := hD_card 0
    have c1 := hD_card 1
    have c2 := hD_card 2
    omega
  have hNe : (S \ (D 0 ∪ D 1 ∪ D 2)).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hEmp ↦ ?_
    have hSub : S ⊆ D 0 ∪ D 1 ∪ D 2 := Finset.sdiff_eq_empty_iff_subset.mp hEmp
    exact (Finset.card_le_card hSub).not_gt hUnionLt
  obtain ⟨x, hx⟩ := hNe
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hx
  obtain ⟨hxS, hNot⟩ := hx
  push Not at hNot
  obtain ⟨⟨hd0, hd1⟩, hd2⟩ := hNot
  have hxA : ∀ k : Fin 3, x ∉ D k → x ∈ A k := fun k hxk ↦ by
    by_contra hxAk
    exact hxk (Finset.mem_sdiff.mpr ⟨hxS, fun hInt ↦ hxAk (Finset.mem_inter.mp hInt).1⟩)
  exact ⟨x, fun k ↦ by fin_cases k; exacts [hxA 0 hd0, hxA 1 hd1, hxA 2 hd2]⟩

/-- **Non-degenerate multi-supercritical intended-domain witness on `Fin 5`**: at $n = 5$ and
$r = 3$, the vector $p = (4/5, 3/4, 7/10, 1/2, 1/3)$ has three supercritical coordinates above
$(3 - 1) / 3 = 2 / 3$ (so $p_1 = 3 / 4 > 2 / 3$ lies strictly outside the $p_1 < (r - 1) / r$
regime while `padProb p 3 = 1 / 2 < 2 / 3`), and the non-star $3$-wise intersecting family
$\mathcal{A} = \{A \subseteq \mathrm{Fin}\,5 \mid 3 \le |A \cap \{0, 1, 2, 3\}|\}$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) < p_0 = 4 / 5 = \mu_{\mathbf{p}}(\mathcal{S}_0)$. -/
theorem exists_multi_supercritical_witness_fin_five :
    ∃ (p : Fin 5 → ℝ) (𝒜 : Finset (Finset (Fin 5))),
      p 0 < 1 ∧
      Antitone p ∧
      0 < p 4 ∧
      (3 - 1 : ℝ) / 3 < p 1 ∧
      #(Finset.univ.filter fun i : Fin 5 ↦ (3 - 1 : ℝ) / 3 < p i) = 3 ∧
      padProb p 3 < (3 - 1 : ℝ) / 3 ∧
      IsRWiseIntersecting 3 𝒜 ∧
      (∀ i : Fin 5, 𝒜 ≠ starSet i) ∧
      vecBiasedMeasure p 𝒜 < p 0 ∧
      vecBiasedMeasure p (starSet 0) = 4 / 5 := by
  let p : Fin 5 → ℝ := ![4 / 5, 3 / 4, 7 / 10, 1 / 2, 1 / 3]
  let S : Finset (Fin 5) := {0, 1, 2, 3}
  let 𝒜 : Finset (Finset (Fin 5)) := Finset.univ.filter fun A ↦ 3 ≤ #(A ∩ S)
  have hp0_lt : p 0 < 1 := by norm_num [p]
  have hp_anti : Antitone p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> norm_num
  have hp4_pos : 0 < p 4 := by norm_num [p]
  have hp1_gt : (3 - 1 : ℝ) / 3 < p 1 := by norm_num [p]
  have hSuperCard : #(Finset.univ.filter fun i : Fin 5 ↦ (3 - 1 : ℝ) / 3 < p i) = 3 := by
    have hEq : (Finset.univ.filter fun i : Fin 5 ↦ (3 - 1 : ℝ) / 3 < p i) = {0, 1, 2} := by
      ext i
      fin_cases i <;> simp [p] <;> norm_num
    rw [hEq]
    decide
  have hPad : padProb p 3 < (3 - 1 : ℝ) / 3 := by
    rw [padProb_of_lt p (by decide : 3 < 5)]
    simp [p]
    norm_num
  have hS_card : #S = 4 := by decide
  have h𝒜_int : IsRWiseIntersecting 3 𝒜 :=
    isRWiseIntersecting_three_of_card_inter_ge_three hS_card
      fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have hNotStar : ∀ i : Fin 5, 𝒜 ≠ starSet i := by
    intro i hEq
    have hMem : ({i} : Finset (Fin 5)) ∈ 𝒜 := by
      rw [hEq, mem_starSet, Finset.mem_singleton]
    have hCardLe : #(({i} : Finset (Fin 5)) ∩ S) ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    have hCardGe : 3 ≤ #(({i} : Finset (Fin 5)) ∩ S) := (Finset.mem_filter.mp hMem).2
    omega
  have hStrict : vecBiasedMeasure p 𝒜 < p 0 := by
    have hLe : vecBiasedMeasure p 𝒜 ≤ p 0 :=
      vecBiasedMeasure_le_first_of_padProb_lt (by decide : 1 ≤ 5) (by decide : 3 ≤ 3)
        hp0_lt hp_anti hp4_pos hPad h𝒜_int
    refine hLe.lt_of_ne fun hEq ↦ ?_
    obtain ⟨i, _, hiStar⟩ :=
      (vecBiasedMeasure_eq_first_iff_exists_starSet (by decide : 1 ≤ 5) (by decide : 3 ≤ 3)
        hp0_lt hp_anti hp4_pos hPad h𝒜_int).mp hEq
    exact hNotStar i hiStar
  refine ⟨p, 𝒜, hp0_lt, hp_anti, hp4_pos, hp1_gt, hSuperCard, hPad, h𝒜_int, hNotStar, hStrict, ?_⟩
  rw [vecBiasedMeasure_starSet]
  simp [p]

/-- **Sharpness of `padProb p r < (r - 1) / r` on `Fin 4`**: at $n = 4$ and $r = 3$, the constant
vector $p = (4/5, 4/5, 4/5, 4/5)$ satisfies $0 < p_3 \le \cdots \le p_0 < 1$ with four
supercritical coordinates (`padProb p 3 = 4 / 5 > 2 / 3`), and the $3$-wise intersecting family
$\mathcal{A} = \{A \subseteq \mathrm{Fin}\,4 \mid 3 \le |A|\}$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) = 512 / 625 > 4 / 5 = p_0$. -/
theorem exists_counterexample_supercritical_fourth_coord_fin_four :
    ∃ (p : Fin 4 → ℝ) (𝒜 : Finset (Finset (Fin 4))),
      p 0 < 1 ∧
      Antitone p ∧
      0 < p 3 ∧
      (3 - 1 : ℝ) / 3 < padProb p 3 ∧
      IsRWiseIntersecting 3 𝒜 ∧
      vecBiasedMeasure p 𝒜 = 512 / 625 ∧
      p 0 < vecBiasedMeasure p 𝒜 := by
  let p : Fin 4 → ℝ := fun _ ↦ 4 / 5
  let 𝒜 : Finset (Finset (Fin 4)) := Finset.univ.filter fun A ↦ 3 ≤ #A
  have h𝒜_int : IsRWiseIntersecting 3 𝒜 :=
    isRWiseIntersecting_three_of_card_inter_ge_three (S := Finset.univ) (by decide)
      fun A hA ↦ by simpa using (Finset.mem_filter.mp hA).2
  have hWeight : ∀ A : Finset (Fin 4),
      vecBiasedWeight p A = (4 / 5 : ℝ) ^ #A * (1 / 5 : ℝ) ^ (4 - #A) := by
    intro A
    dsimp only [p]
    rw [vecBiasedWeight_def, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    norm_num
  have hMeas : vecBiasedMeasure p 𝒜 = 512 / 625 := by
    have hSplit : 𝒜 = (Finset.univ.filter fun A : Finset (Fin 4) ↦ #A = 3) ∪ {Finset.univ} := by
      ext A
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      have hLe : #A ≤ 4 := by simpa [Fintype.card_fin] using Finset.card_le_univ A
      refine ⟨fun hGe ↦ ?_, ?_⟩
      · rcases Nat.eq_or_lt_of_le hLe with hEq4 | hLt4
        · exact Or.inr (Finset.eq_univ_of_card A (by simpa [Fintype.card_fin] using hEq4))
        · exact Or.inl (by omega)
      · rintro (hEq3 | rfl)
        · omega
        · decide
    have hDisj :
        Disjoint (Finset.univ.filter fun A : Finset (Fin 4) ↦ #A = 3) {Finset.univ} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      decide
    have hCard3 : #(Finset.univ.filter fun A : Finset (Fin 4) ↦ #A = 3) = 4 := by decide
    rw [vecBiasedMeasure_eq_sum, hSplit, Finset.sum_union hDisj, Finset.sum_singleton,
      hWeight Finset.univ]
    have hSum3 :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) ↦ #A = 3), vecBiasedWeight p A) =
          ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin 4) ↦ #A = 3),
            (4 / 5 : ℝ) ^ 3 * (1 / 5 : ℝ) ^ 1 :=
      Finset.sum_congr rfl fun A hA ↦ by
        rw [hWeight A, (Finset.mem_filter.mp hA).2]
    rw [hSum3, Finset.sum_const, hCard3, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨p, 𝒜, by norm_num [p], antitone_const, by norm_num [p], ?_, h𝒜_int, hMeas, ?_⟩
  · rw [padProb_of_lt p (by decide : 3 < 4)]
    norm_num [p]
  · rw [hMeas]
    norm_num [p]

/-- **Sharpness of $r \ge 3$ for equality rigidity on `Fin 3`**: at $n = 3$ and $r = 2$, the vector
$p = (3/4, 3/4, 1/2)$ satisfies $0 < p_2 \le p_1 \le p_0 < 1$ with `padProb p 2 = 1 / 2 =
(2 - 1) / 2` and `#(Finset.univ.filter fun i ↦ (2 - 1) / 2 < p i) = 2`, while the majority family
$\mathcal{A} = \{A \subseteq \mathrm{Fin}\,3 \mid 2 \le |A|\}$ is upward closed and $2$-wise
intersecting with $\mu_{\mathbf{p}}(\mathcal{A}) = 3 / 4 = p_0$ yet differs from every star
$\mathcal{S}_i$. -/
theorem exists_non_starSet_equality_r_two_fin_three :
    ∃ (p : Fin 3 → ℝ) (𝒜 : Finset (Finset (Fin 3))),
      p 0 < 1 ∧
      Antitone p ∧
      0 < p 2 ∧
      padProb p 2 = 1 / 2 ∧
      IsUpperSet (𝒜 : Set (Finset (Fin 3))) ∧
      IsRWiseIntersecting 2 𝒜 ∧
      vecBiasedMeasure p 𝒜 = 3 / 4 ∧
      vecBiasedMeasure p 𝒜 = p 0 ∧
      ∀ i : Fin 3, 𝒜 ≠ starSet i := by
  let p : Fin 3 → ℝ := ![3 / 4, 3 / 4, 1 / 2]
  let 𝒜 : Finset (Finset (Fin 3)) := Finset.univ.filter fun A ↦ 2 ≤ #A
  have hp_anti : Antitone p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> norm_num
  have hup : IsUpperSet (𝒜 : Set (Finset (Fin 3))) := by
    intro A B hAB hA
    rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
    exact ⟨Finset.mem_univ B, hA.2.trans (Finset.card_le_card hAB)⟩
  have h𝒜_int : IsRWiseIntersecting 2 𝒜 := by
    rw [isRWiseIntersecting_two_iff]
    intro A hA B hB
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    by_contra hDisj
    have hCard := Finset.card_union_of_disjoint hDisj
    have hLe : #(A ∪ B) ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    omega
  have hMeas : vecBiasedMeasure p 𝒜 = 3 / 4 := by
    have h𝒜_eq : 𝒜 = {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
      dsimp [𝒜]
      decide
    have hEval : ∀ A : Finset (Fin 3),
        vecBiasedWeight p A =
          (if (0 : Fin 3) ∈ A then p 0 else 1 - p 0) *
            (if (1 : Fin 3) ∈ A then p 1 else 1 - p 1) *
            (if (2 : Fin 3) ∈ A then p 2 else 1 - p 2) := by
      intro A
      rw [vecBiasedWeight_eq_prod_ite, Fin.prod_univ_three]
    rw [vecBiasedMeasure_eq_sum, h𝒜_eq]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp_rw [hEval]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, p]
    norm_num
  have hNotStar : ∀ i : Fin 3, 𝒜 ≠ starSet i := by
    intro i hEq
    have hMem : ({i} : Finset (Fin 3)) ∈ 𝒜 := by
      rw [hEq, mem_starSet, Finset.mem_singleton]
    simp [𝒜] at hMem
  refine ⟨p, 𝒜, by norm_num [p], hp_anti, by norm_num [p], ?_, hup, h𝒜_int, hMeas, ?_,
    hNotStar⟩
  · rw [padProb_of_lt p (by decide : 2 < 3)]
    simp [p]
  · rw [hMeas]
    simp [p]

end ConcreteWitnesses

end

end Papers.arxiv_2606_31075
