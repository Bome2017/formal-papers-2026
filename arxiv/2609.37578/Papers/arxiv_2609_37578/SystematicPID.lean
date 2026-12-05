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
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.OuterCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Systematic $t$-PID Correcting Code

Formalizes Section 3.3 (The Full-Systematic Construction) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `pidMarkers`, `pidOuterClass`, `systematicPIDThreshold`,
  `innerPIDSpaceCard_le_card_pidOuterClass`: marker count $r = 7t - 1$, outer class
  $\mathcal{A}_{n,t}$, threshold $n_0(t)$ (`eq:n0`), and $M_{n,t} \le |\mathcal{A}_{n,t}|$.
- `pidSyndromeIdx`, `pidSyndromeOfIdx`, `pidSyndromeIdx_lt`, `pidSyndromeOfIdx_pidSyndromeIdx`,
  `pidSyndromeIdx_injective`: mixed-radix syndrome indexing (`eq:mixed-radix-index`).
- `systematicPIDOuterVec`, `systematicPIDEnc`, `systematicPIDOuterVec_mem`,
  `rankOuterVec_systematicPIDOuterVec`, `isFullSystematic_systematicPIDEnc`,
  `systematicPIDEnc_injective`: full-systematic encoder (`con:full-systematic-pid-encoder`).
- `lowValPositions`, `extractLowSubseq`, `extractLowSubseq_lt_iff`,
  `extractLowSubseq_mem_pidDescendantsExact_of_interleave`, `common_data_pattern`,
  `common_pid_descendant_exact_of_interleave`, `common_pid_descendant_of_interleave`:
  common data pattern reduction (`lem:common-data-pattern`).
- `systematicPIDDec`, `systematicPIDEnc_eq_of_common_descendant`, `systematicPIDDec_eq_some`:
  explicit PID decoder and unique recovery (`con:full-systematic-pid-decoder`).
- `systematicPIDCode`, `systematicPIDCode_isPIDCode`, `systematicPIDCode_redundancy`,
  `main_systematic_pid`: codebook, $t$-PID correction, exact decoding, and
  $(7t - 1)\log_2 n + O_t(1)$ redundancy (`thm:main-systematic-pid`).

## Source correspondence & errata

- `main_paper/pid.tex` (`subsec:full-systematic-composition`, `eq:n0`, `eq:mixed-radix-index`,
  `con:full-systematic-pid-encoder`, `lem:common-data-pattern`, `con:full-systematic-pid-decoder`,
  `thm:main-systematic-pid`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Parameters and Threshold (`eq:n0`) -/

/-- Number of redundancy markers $r = 7t - 1$ for the full-systematic $t$-PID construction. -/
def pidMarkers (t : ℕ) : ℕ := 7 * t - 1

lemma pidMarkers_def (t : ℕ) : pidMarkers t = 7 * t - 1 := by rfl

/-- Outer syndrome class $\mathcal{A}_{n,t} = \mathcal{A}_{n,7t-1,t}$ for the PID code. -/
noncomputable def pidOuterClass (n t : ℕ) : Finset (Fin (7 * t - 1) → Fin (n + 1)) :=
  outerCodeClass n (7 * t - 1) t

lemma pidOuterClass_def (n t : ℕ) :
    pidOuterClass n t = outerCodeClass n (7 * t - 1) t := by rfl

/-- Threshold $n_0(t) = \max\{t + 1, C_t B_{7t-1,t} Q_{7t-1,t}\}$ (`eq:n0`). -/
def systematicPIDThreshold (t : ℕ) : ℕ :=
  max (t + 1) (innerPIDConst t * outerColorCount (7 * t - 1) t * outerMomentConst (7 * t - 1) t)

lemma systematicPIDThreshold_def (t : ℕ) :
    systematicPIDThreshold t =
      max (t + 1)
        (innerPIDConst t * outerColorCount (7 * t - 1) t * outerMomentConst (7 * t - 1) t) := by rfl

private lemma t_add_one_le_of_threshold {n t : ℕ} (hn : systematicPIDThreshold t ≤ n) :
    t + 1 ≤ n := by rw [systematicPIDThreshold_def] at hn; exact le_trans (le_max_left _ _) hn

/-- Cardinality inequality $M_{n,t} \le |\mathcal{A}_{n,t}|$ for $t \ge 1$ and $n \ge n_0(t)$
(`eq:n0`). -/
theorem innerPIDSpaceCard_le_card_pidOuterClass {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicPIDThreshold t ≤ n) :
    innerPIDSpaceCard n t ≤ (pidOuterClass n t).card := by
  rw [systematicPIDThreshold_def] at hn
  set B := outerColorCount (7 * t - 1) t; set Q := outerMomentConst (7 * t - 1) t
  have ht1 : t + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hC : innerPIDConst t * B * Q ≤ n := le_trans (le_max_right _ _) hn
  have hM : innerPIDSpaceCard n t ≤ innerPIDConst t * n ^ (6 * t - 2) :=
    (innerPIDSpaceCard_lt ht ht1).1.le.trans (innerPIDSpaceCard_lt ht ht1).2
  have hA := card_outerCodeClass_ge_nat (n := n) (r := 7 * t - 1) (t := t) (by omega)
  have hexp : 7 * t - 1 - t = (6 * t - 2) + 1 := by omega
  rw [pidOuterClass_def]
  refine Nat.le_of_mul_le_mul_left ?_
    (Nat.mul_pos (outerColorCount_pos (7 * t - 1) t) (outerMomentConst_pos (7 * t - 1) t))
  calc B * Q * innerPIDSpaceCard n t
      ≤ B * Q * (innerPIDConst t * n ^ (6 * t - 2)) := Nat.mul_le_mul_left _ hM
    _ = (innerPIDConst t * B * Q) * n ^ (6 * t - 2) := by ring
    _ ≤ n * n ^ (6 * t - 2) := Nat.mul_le_mul_right _ hC
    _ = n ^ ((6 * t - 2) + 1) := by rw [pow_succ']
    _ ≤ (n + 1) ^ ((6 * t - 2) + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
    _ = (n + 1) ^ (7 * t - 1 - t) := by rw [hexp]
    _ ≤ B * Q * (outerCodeClass n (7 * t - 1) t).card := hA

/-! ### 2. Mixed-Radix Syndrome Indexing (`eq:mixed-radix-index`) -/

/-- Mixed-radix integer index $\mathrm{idx}(a_1, a_2, b_1, b_2) =
((a_1 n + a_2) q_1 + b_1) q_1 + b_2$ (`eq:mixed-radix-index`). -/
def pidSyndromeIdx (n t : ℕ)
    (γ : ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) : ℕ :=
  ((γ.1.val * n + γ.2.1.val) * pidQ1 n t + γ.2.2.1.val) * pidQ1 n t + γ.2.2.2.val

lemma pidSyndromeIdx_def (n t : ℕ)
    (γ : ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) :
    pidSyndromeIdx n t γ =
      ((γ.1.val * n + γ.2.1.val) * pidQ1 n t + γ.2.2.1.val) * pidQ1 n t + γ.2.2.2.val := by rfl

/-- Explicit Euclidean mixed-radix inversion of `pidSyndromeIdx` (`eq:mixed-radix-index`). -/
def pidSyndromeOfIdx (n t q : ℕ) :
    ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t) :=
  let q₁ := pidQ1 n t; let r₁ := q / q₁; let r₂ := r₁ / q₁
  (((r₂ / n : ℕ) : ZMod n), ((r₂ % n : ℕ) : ZMod n),
    ((r₁ % q₁ : ℕ) : ZMod q₁), ((q % q₁ : ℕ) : ZMod q₁))

lemma pidSyndromeOfIdx_def (n t q : ℕ) :
    pidSyndromeOfIdx n t q =
      (((((q / pidQ1 n t) / pidQ1 n t) / n : ℕ) : ZMod n),
        ((((q / pidQ1 n t) / pidQ1 n t) % n : ℕ) : ZMod n),
        (((q / pidQ1 n t) % pidQ1 n t : ℕ) : ZMod (pidQ1 n t)),
        ((q % pidQ1 n t : ℕ) : ZMod (pidQ1 n t))) := by rfl

private lemma innerPIDSpaceCard_eq_mul {n t : ℕ} (hn : 1 ≤ n) :
    innerPIDSpaceCard n t = n ^ 2 * (pidQ1 n t) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [← card_innerPIDSyndrome_codomain n t]; simp only [Fintype.card_prod, ZMod.card]; ring

private lemma mul_add_div_mod {a b m : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b :=
  ⟨by rw [mul_comm a m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero],
   by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]⟩

/-- Every mixed-radix syndrome index lies strictly below $M_{n,t}$ for $n \ge 1$
(`eq:mixed-radix-index`). -/
theorem pidSyndromeIdx_lt {n t : ℕ} (hn : 1 ≤ n)
    (γ : ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) :
    pidSyndromeIdx n t γ < innerPIDSpaceCard n t := by
  have : NeZero n := ⟨by omega⟩
  have h1 : γ.1.val * n + γ.2.1.val < n ^ 2 := by nlinarith [ZMod.val_lt γ.1, ZMod.val_lt γ.2.1]
  have h2 : (γ.1.val * n + γ.2.1.val) * pidQ1 n t + γ.2.2.1.val < n ^ 2 * pidQ1 n t := by
    nlinarith [ZMod.val_lt γ.2.2.1, (pidQ1_prime n t).pos]
  rw [pidSyndromeIdx_def, innerPIDSpaceCard_eq_mul hn]
  nlinarith [ZMod.val_lt γ.2.2.2, (pidQ1_prime n t).pos]

/-- Left-inverse identity: `pidSyndromeOfIdx` exactly inverts `pidSyndromeIdx` for $n \ge 1$
(`eq:mixed-radix-index`). -/
@[simp]
theorem pidSyndromeOfIdx_pidSyndromeIdx {n t : ℕ} (hn : 1 ≤ n)
    (γ : ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) :
    pidSyndromeOfIdx n t (pidSyndromeIdx n t γ) = γ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hd₁, hm₁⟩ := mul_add_div_mod (a := (γ.1.val * n + γ.2.1.val) * pidQ1 n t + γ.2.2.1.val)
    (ZMod.val_lt γ.2.2.2)
  obtain ⟨hd₂, hm₂⟩ := mul_add_div_mod (a := γ.1.val * n + γ.2.1.val) (ZMod.val_lt γ.2.2.1)
  obtain ⟨hd₃, hm₃⟩ := mul_add_div_mod (a := γ.1.val) (ZMod.val_lt γ.2.1)
  rw [pidSyndromeOfIdx_def, pidSyndromeIdx_def, hd₁, hm₁, hd₂, hm₂, hd₃, hm₃]
  simp only [ZMod.natCast_zmod_val]

/-- Injectivity of the mixed-radix syndrome index for $n \ge 1$ (`eq:mixed-radix-index`). -/
theorem pidSyndromeIdx_injective {n t : ℕ} (hn : 1 ≤ n) :
    Function.Injective (pidSyndromeIdx n t) := fun _ _ h ↦ by
  have h' := congrArg (pidSyndromeOfIdx n t) h
  rwa [pidSyndromeOfIdx_pidSyndromeIdx hn, pidSyndromeOfIdx_pidSyndromeIdx hn] at h'

/-! ### 3. Full-Systematic PID Encoder (`con:full-systematic-pid-encoder`) -/

/-- Outer marker vector $z^{(q)} \in \mathcal{A}_{n,t}$ unranked from
$q = \mathrm{idx}(\kappa_{n,t}(\mu))$ (`con:full-systematic-pid-encoder`). -/
noncomputable def systematicPIDOuterVec (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    Fin (7 * t - 1) → Fin (n + 1) :=
  let q := pidSyndromeIdx n t (innerPIDSyndrome n t μ)
  if hq : q < (pidOuterClass n t).card then unrankOuterVec (pidOuterClass n t) q hq else fun _ ↦ 0

lemma systematicPIDOuterVec_def (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    systematicPIDOuterVec n t μ =
      if hq : pidSyndromeIdx n t (innerPIDSyndrome n t μ) < (pidOuterClass n t).card then
        unrankOuterVec (pidOuterClass n t) (pidSyndromeIdx n t (innerPIDSyndrome n t μ)) hq
      else fun _ ↦ 0 := by rfl

/-- Full-systematic $t$-PID encoder $\mathrm{Enc}_{n,t}^{\mathrm{PID}}(\mu) =
\mathrm{Int}_{z(\mu)}(\mu) \in \mathcal{S}_{n + 7t - 1}$ (`con:full-systematic-pid-encoder`). -/
noncomputable def systematicPIDEnc (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + (7 * t - 1))) :=
  interleavePerm (systematicPIDOuterVec n t μ) μ

lemma systematicPIDEnc_def (n t : ℕ) (μ : Equiv.Perm (Fin n)) :
    systematicPIDEnc n t μ = interleavePerm (systematicPIDOuterVec n t μ) μ := by rfl

private lemma pidSyndromeIdx_lt_card_pidOuterClass {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicPIDThreshold t ≤ n) (μ : Equiv.Perm (Fin n)) :
    pidSyndromeIdx n t (innerPIDSyndrome n t μ) < (pidOuterClass n t).card := by
  have ht1 : t + 1 ≤ n := t_add_one_le_of_threshold hn
  exact lt_of_lt_of_le (pidSyndromeIdx_lt (by omega) _)
    (innerPIDSpaceCard_le_card_pidOuterClass ht hn)

/-- For $t \ge 1$ and $n \ge n_0(t)$, `systematicPIDOuterVec n t μ` belongs to
$\mathcal{A}_{n,t}$. -/
theorem systematicPIDOuterVec_mem {n t : ℕ} (ht : 1 ≤ t) (hn : systematicPIDThreshold t ≤ n)
    (μ : Equiv.Perm (Fin n)) : systematicPIDOuterVec n t μ ∈ pidOuterClass n t := by
  rw [systematicPIDOuterVec_def]
  simp only [pidSyndromeIdx_lt_card_pidOuterClass ht hn μ, ↓reduceDIte, unrankOuterVec_mem]

/-- Lexicographic rank of `systematicPIDOuterVec n t μ` in $\mathcal{A}_{n,t}$ equals the
mixed-radix inner syndrome index. -/
theorem rankOuterVec_systematicPIDOuterVec {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicPIDThreshold t ≤ n) (μ : Equiv.Perm (Fin n)) :
    rankOuterVec (pidOuterClass n t) (systematicPIDOuterVec n t μ) =
      pidSyndromeIdx n t (innerPIDSyndrome n t μ) := by
  rw [systematicPIDOuterVec_def]
  simp only [pidSyndromeIdx_lt_card_pidOuterClass ht hn μ, ↓reduceDIte, rankOuterVec_unrankOuterVec]

/-- `systematicPIDEnc n t` is a full-systematic encoder (`con:full-systematic-pid-encoder`). -/
theorem isFullSystematic_systematicPIDEnc (n t : ℕ) : IsFullSystematic (systematicPIDEnc n t) := by
  rw [show systematicPIDEnc n t = fun μ ↦ interleavePerm (systematicPIDOuterVec n t μ) μ from
    funext fun μ ↦ systematicPIDEnc_def n t μ]
  exact isFullSystematic_interleavePerm (systematicPIDOuterVec n t)

/-- `systematicPIDEnc n t` is injective on $\mathcal{S}_n$. -/
theorem systematicPIDEnc_injective (n t : ℕ) :
    Function.Injective (systematicPIDEnc n t) := (isFullSystematic_systematicPIDEnc n t).1

/-! ### 4. Low-Value Subsequence Extraction and Lemma `lem:common-data-pattern` -/

private lemma orderEmbOfFin_cast_eq {α : Type*} [LinearOrder α] {a b : ℕ} (S : Finset α)
    (ha : S.card = a) (hb : S.card = b) (i : Fin a) (j : Fin b) (hij : i.val = j.val) :
    S.orderEmbOfFin ha i = S.orderEmbOfFin hb j := by
  subst ha hb; exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hij)

/-- Positions of `y : Equiv.Perm (Fin m)` whose value is strictly less than `a`. -/
def lowValPositions {m : ℕ} (a : ℕ) (y : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (y i).val < a

lemma lowValPositions_def {m : ℕ} (a : ℕ) (y : Equiv.Perm (Fin m)) :
    lowValPositions a y = Finset.univ.filter fun i : Fin m ↦ (y i).val < a := by rfl

@[simp]
lemma mem_lowValPositions_iff {m : ℕ} {a : ℕ} {y : Equiv.Perm (Fin m)} {i : Fin m} :
    i ∈ lowValPositions a y ↔ (y i).val < a := by rw [lowValPositions_def]; simp

/-- For $a \le m$, exactly $a$ positions of `y : Equiv.Perm (Fin m)` have value `< a`. -/
lemma card_lowValPositions {m a : ℕ} (ha : a ≤ m) (y : Equiv.Perm (Fin m)) :
    (lowValPositions a y).card = a := by
  rw [← Finset.card_image_of_injective _ y.injective,
    show (lowValPositions a y).image y = Finset.univ.filter fun v : Fin m ↦ v.val < a by
      ext v; simp only [Finset.mem_image, mem_lowValPositions_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hv⟩ ↦ hv ▸ hi, fun hv ↦ ⟨y.symm v, by simpa using hv, by simp⟩⟩,
    card_fin_filter_lt ha]

/-- Standardization of the subsequence of `y : Equiv.Perm (Fin m)` consisting of entries with value
strictly less than `a` (returns `1` when `a > m`). -/
def extractLowSubseq (m a : ℕ) (y : Equiv.Perm (Fin m)) : Equiv.Perm (Fin a) :=
  if ha : a ≤ m then
    (finCongr (card_lowValPositions ha y)).permCongr (std (subseq y (lowValPositions a y)))
  else 1

lemma extractLowSubseq_def (m a : ℕ) (y : Equiv.Perm (Fin m)) :
    extractLowSubseq m a y =
      if ha : a ≤ m then
        (finCongr (card_lowValPositions ha y)).permCongr (std (subseq y (lowValPositions a y)))
      else 1 := by rfl

/-- Order-preserving characterization of `extractLowSubseq`: for `a ≤ m`, `extractLowSubseq m a y`
preserves the relative order of the entries of `y` with value `< a`. -/
theorem extractLowSubseq_lt_iff {m a : ℕ} (ha : a ≤ m) (y : Equiv.Perm (Fin m)) (i j : Fin a) :
    extractLowSubseq m a y i < extractLowSubseq m a y j ↔
      y ((lowValPositions a y).orderEmbOfFin (card_lowValPositions ha y) i) <
        y ((lowValPositions a y).orderEmbOfFin (card_lowValPositions ha y) j) := by
  rw [extractLowSubseq_def]; simp only [ha, ↓reduceDIte]
  change std (subseq y _) _ < std (subseq y _) _ ↔ _
  rw [std_lt_iff_of_injective (subseq_injective y.injective _)]
  simp only [subseq_apply]
  rw [orderEmbOfFin_cast_eq _ rfl _ _ i rfl, orderEmbOfFin_cast_eq _ rfl _ _ j rfl]

lemma extractLowSubseq_permCongr {m₁ m₂ a : ℕ} (h : m₁ = m₂) (y : Equiv.Perm (Fin m₁)) :
    extractLowSubseq m₂ a ((finCongr h).permCongr y) = extractLowSubseq m₁ a y := by
  subst h; have : (finCongr rfl).permCongr y = y := by ext i; rfl
  rw [this]

private lemma interleavePerm_data_orderEmb {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (i : Fin n) :
    let S := Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none
    have hS : S.card = n := by rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
    interleavePerm z μ (S.orderEmbOfFin hS i) = (μ i).castAdd r := by
  intro S hS; set p := S.orderEmbOfFin hS i; have hpS := Finset.orderEmbOfFin_mem S hS i
  have hp : gapWordFn z p = none := (Finset.mem_filter.mp hpS).2
  have hcnt : (⟨((gapWord n r z).take p.val).count none,
      count_none_take_lt_of_eq_none z hp⟩ : Fin n) = i := by
    refine Fin.ext ?_; dsimp only; rw [count_none_take_gapWord, card_filter_lt_eq_rank S hpS]
    exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply ⟨i.val, hS.symm ▸ i.isLt⟩)
  rw [interleavePerm_apply, interleaveFun_of_none z μ hp, hcnt]

private lemma delPID_interleavePerm_lt_surviving_iff {n r : ℕ} (z : Fin r → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (I : Finset (Fin (n + r))) (k : Fin (n + r - I.card)) :
    let δ := I.card - (deletedMarkers z I).card
    have hIc : Iᶜ.card = n + r - I.card := by rw [Finset.card_compl, Fintype.card_fin]
    (delPID I (interleavePerm z μ) k).val < n - δ ↔
      gapWordFn z (Iᶜ.orderEmbOfFin hIc k) = none := by
  intro δ hIc; set π := interleavePerm z μ; set p := Iᶜ.orderEmbOfFin hIc k
  obtain ⟨hsurv, _⟩ := card_survivingData_eq z I
  rw [delPID_def, std_val_eq_card_lt (delSID_injective I π.injective),
    show (Finset.univ.filter fun j ↦ delSID I π j < delSID I π k) =
      Finset.univ.filter fun j ↦ π (Iᶜ.orderEmbOfFin hIc j) < π p from rfl,
    card_filter_orderEmbOfFin Iᶜ hIc (fun q ↦ π q < π p)]
  cases hgp : gapWordFn z p with
  | none =>
    simp only [iff_true]
    have hp_in : p ∈ Iᶜ.filter fun q ↦ gapWordFn z q = none :=
      Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Iᶜ hIc k, hgp⟩
    have hc : (Iᶜ.filter fun q ↦ π q < π p).card ≤
        ((Iᶜ.filter fun q ↦ gapWordFn z q = none).erase p).card :=
      Finset.card_le_card fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqIc, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun hqp ↦ hlt.ne (by rw [hqp]),
          Finset.mem_filter.mpr ⟨hqIc, (interleavePerm_lt_iff z μ q).mp
            (lt_trans hlt ((interleavePerm_lt_iff z μ p).mpr hgp))⟩⟩
    rw [Finset.card_erase_of_mem hp_in, hsurv] at hc
    have hpos : 0 < n - δ := hsurv ▸ Finset.card_pos.mpr ⟨p, hp_in⟩; omega
  | some m₀ =>
    simp only [reduceCtorEq, iff_false, not_lt]
    have hπp : (π p).val = n + m₀ := interleaveFun_of_some z μ hgp
    exact hsurv ▸ Finset.card_le_card fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqIc, hgq⟩
      have hqn : (π q).val < n := (interleavePerm_lt_iff z μ q).mpr hgq
      exact Finset.mem_filter.mpr ⟨hqIc, show (π q).val < (π p).val by omega⟩

/-- Restricting a PID descendant `y` of `interleavePerm z μ` (deleting `I`, with `δ` deleted data
positions) to values `< n - δ'` for any `δ ≤ δ' ≤ n` yields an exact-`δ'` PID descendant of `μ`. -/
theorem extractLowSubseq_mem_pidDescendantsExact_of_interleave {n r d δ' : ℕ}
    (z : Fin r → Fin (n + 1)) (μ : Equiv.Perm (Fin n)) {I : Finset (Fin (n + r))}
    (hI : I.card = d) {y : Equiv.Perm (Fin (n + r - d))}
    (hy : (finCongr (congrArg (n + r - ·) hI)).permCongr (delPID I (interleavePerm z μ)) = y)
    (hδ' : I.card - (deletedMarkers z I).card ≤ δ') (hδ'n : δ' ≤ n) :
    extractLowSubseq (n + r - d) (n - δ') y ∈ pidDescendantsExact δ' μ := by
  subst hy; rw [extractLowSubseq_permCongr]; set y₀ := delPID I (interleavePerm z μ)
  have hIc : Iᶜ.card = n + r - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hle : n - δ' ≤ n + r - I.card := (Nat.sub_le_sub_left hδ' n).trans
    ((card_survivingData_eq z I).1 ▸ (Finset.card_filter_le _ _).trans_eq hIc)
  have hL := card_lowValPositions hle y₀
  let f₁ : Fin (n - δ') ↪o Fin (n + r) :=
    ((lowValPositions (n - δ') y₀).orderEmbOfFin hL).trans (Iᶜ.orderEmbOfFin hIc)
  set Sdata := Finset.univ.filter fun p : Fin (n + r) ↦ gapWordFn z p = none
  have hSdata : Sdata.card = n := by rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  have hf₁_mem : ∀ k : Fin (n - δ'), f₁ k ∈ Sdata := fun k ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (delPID_interleavePerm_lt_surviving_iff z μ I _).mp
      (lt_of_lt_of_le (mem_lowValPositions_iff.mp (Finset.orderEmbOfFin_mem _ hL k))
        (Nat.sub_le_sub_left hδ' n))⟩
  let eSurv : Fin (n - δ') ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun k ↦ (Sdata.orderIsoOfFin hSdata).symm ⟨f₁ k, hf₁_mem k⟩) fun _ _ hab ↦ by
      rw [← (Sdata.orderIsoOfFin hSdata).lt_iff_lt]; simpa using f₁.strictMono hab
  have heSurv_eq : ∀ k, Sdata.orderEmbOfFin hSdata (eSurv k) = f₁ k := fun k ↦
    congrArg Subtype.val ((Sdata.orderIsoOfFin hSdata).apply_symm_apply ⟨f₁ k, hf₁_mem k⟩)
  let J : Finset (Fin n) := (Finset.univ.map eSurv.toEmbedding)ᶜ
  have hJ : J.card = δ' := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hJc : Jᶜ.card = n - J.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hJc' : Jᶜ.card = n - δ' := by omega
  have heSurv_ord : eSurv = Jᶜ.orderEmbOfFin hJc' := Finset.orderEmbOfFin_unique' hJc' fun k ↦ by
    rw [compl_compl]; exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hJc_apply : ∀ k, Jᶜ.orderEmbOfFin hJc ((finCongr (congrArg (n - ·) hJ)).symm k) = eSurv k :=
    fun k ↦ (orderEmbOfFin_cast_eq Jᶜ hJc hJc' _ k rfl).trans (congrArg (· k) heSurv_ord.symm)
  refine mem_pidDescendantsExact_iff.mpr ⟨J, hJ, ?_⟩
  have hg : Function.Injective (fun k ↦ μ (eSurv k)) := μ.injective.comp eSurv.injective
  refine (eq_std_of_lt_iff hg fun i j ↦ ?_).trans (eq_std_of_lt_iff hg fun i j ↦ ?_).symm
  · change delPID J μ _ < delPID J μ _ ↔ _
    rw [delPID_def, std_lt_iff_of_injective (delSID_injective J μ.injective)]
    simp only [delSID_apply, hJc_apply]
  · rw [extractLowSubseq_lt_iff hle y₀ i j]
    change delPID I (interleavePerm z μ) _ < delPID I (interleavePerm z μ) _ ↔ _
    rw [delPID_def, std_lt_iff_of_injective (delSID_injective I (interleavePerm z μ).injective)]
    simp only [delSID_apply]; change interleavePerm z μ (f₁ i) < interleavePerm z μ (f₁ j) ↔ _
    rw [← heSurv_eq i, ← heSurv_eq j, interleavePerm_data_orderEmb z μ,
      interleavePerm_data_orderEmb z μ]; rfl

/-- **Common Data Pattern** (`lem:common-data-pattern`): if `interleavePerm z μ` and
`interleavePerm z' ν` produce a common `d`-PID descendant `y`, with `δμ` and `δν` deleted data
symbols respectively, then `μ` and `ν` share a common exact-`max δμ δν` PID descendant (with
`max δμ δν ≤ d`). -/
theorem common_data_pattern {n r d : ℕ} {z z' : Fin r → Fin (n + 1)}
    {μ ν : Equiv.Perm (Fin n)} {I I' : Finset (Fin (n + r))}
    (hI : I.card = d) (hI' : I'.card = d) {y : Equiv.Perm (Fin (n + r - d))}
    (hμ : (finCongr (congrArg (n + r - ·) hI)).permCongr (delPID I (interleavePerm z μ)) = y)
    (hν : (finCongr (congrArg (n + r - ·) hI')).permCongr (delPID I' (interleavePerm z' ν)) = y) :
    let δμ := I.card - (deletedMarkers z I).card
    let δν := I'.card - (deletedMarkers z' I').card
    max δμ δν ≤ d ∧
      ∃ x : Equiv.Perm (Fin (n - max δμ δν)),
        x ∈ pidDescendantsExact (max δμ δν) μ ∧ x ∈ pidDescendantsExact (max δμ δν) ν := by
  intro δμ δν
  have hmax : max δμ δν ≤ n := max_le (card_survivingData_eq z I).2 (card_survivingData_eq z' I').2
  exact ⟨by omega, extractLowSubseq (n + r - d) (n - max δμ δν) y,
    extractLowSubseq_mem_pidDescendantsExact_of_interleave z μ hI hμ (le_max_left _ _) hmax,
    extractLowSubseq_mem_pidDescendantsExact_of_interleave z' ν hI' hν (le_max_right _ _) hmax⟩

/-- Exact-length wrapper of `lem:common-data-pattern`: a common `d`-PID descendant of two
interleaved codewords yields a common exact-`m'` PID descendant of `μ` and `ν` for some `m' ≤ d`. -/
theorem common_pid_descendant_exact_of_interleave {n r d : ℕ} {z z' : Fin r → Fin (n + 1)}
    {μ ν : Equiv.Perm (Fin n)} {y : Equiv.Perm (Fin (n + r - d))}
    (hμ : y ∈ pidDescendantsExact d (interleavePerm z μ))
    (hν : y ∈ pidDescendantsExact d (interleavePerm z' ν)) :
    ∃ m' ≤ d, ∃ x : Equiv.Perm (Fin (n - m')),
      x ∈ pidDescendantsExact m' μ ∧ x ∈ pidDescendantsExact m' ν := by
  obtain ⟨I, hI, hIeq⟩ := mem_pidDescendantsExact_iff.mp hμ
  obtain ⟨I', hI', hI'eq⟩ := mem_pidDescendantsExact_iff.mp hν
  obtain ⟨hmax, x, hxμ, hxν⟩ := common_data_pattern hI hI' hIeq hI'eq
  exact ⟨_, hmax, x, hxμ, hxν⟩

/-- Up-to-`t` wrapper of `lem:common-data-pattern`: if `d ≤ t` and two interleaved codewords share
a `d`-PID descendant, then `μ` and `ν` share an up-to-`t` PID descendant. -/
theorem common_pid_descendant_of_interleave {n r t d : ℕ} (hd : d ≤ t)
    {z z' : Fin r → Fin (n + 1)} {μ ν : Equiv.Perm (Fin n)} {y : Equiv.Perm (Fin (n + r - d))}
    (hμ : y ∈ pidDescendantsExact d (interleavePerm z μ))
    (hν : y ∈ pidDescendantsExact d (interleavePerm z' ν)) :
    ∃ w : Σ k : ℕ, Equiv.Perm (Fin k), w ∈ pidDescendantsLe t μ ∧ w ∈ pidDescendantsLe t ν := by
  obtain ⟨m', hm', x, hxμ, hxν⟩ := common_pid_descendant_exact_of_interleave hμ hν
  have hrefl : (finCongr (rfl : n - m' = n - m')).symm.permCongr x = x := by ext i; rfl
  exact ⟨⟨n - m', x⟩, mem_pidDescendantsLe_iff.mpr ⟨m', hm'.trans hd, rfl, by rwa [hrefl]⟩,
    mem_pidDescendantsLe_iff.mpr ⟨m', hm'.trans hd, rfl, by rwa [hrefl]⟩⟩

/-! ### 5. Full-Systematic PID Decoder (`con:full-systematic-pid-decoder`) -/

/-- Explicit systematic $t$-PID decoder (`con:full-systematic-pid-decoder`): projects `y` to the
outer channel, recovers the marker vector `z` and inner syndrome `γ`, and searches over data
deletion counts `δ ≤ d` and `δ`-PID parents `μ'` of `extractLowSubseq _ (n - δ) y`. -/
noncomputable def systematicPIDDec (n t d : ℕ) (y : Equiv.Perm (Fin (n + (7 * t - 1) - d))) :
    Option (Equiv.Perm (Fin n)) :=
  match outerDictLookup t (pidOuterClass n t) (thetaProj n y) with
  | none => none
  | some z =>
    let q := rankOuterVec (pidOuterClass n t) z
    if q < innerPIDSpaceCard n t then
      let γ := pidSyndromeOfIdx n t q
      (List.range (d + 1)).findSome? fun δ ↦ (permList n).find? fun μ' ↦
        decide (extractLowSubseq (n + (7 * t - 1) - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
          innerPIDSyndrome n t μ' = γ ∧ y ∈ pidDescendantsExact d (interleavePerm z μ'))
    else none

lemma systematicPIDDec_def (n t d : ℕ) (y : Equiv.Perm (Fin (n + (7 * t - 1) - d))) :
    systematicPIDDec n t d y =
      match outerDictLookup t (pidOuterClass n t) (thetaProj n y) with
      | none => none
      | some z =>
        let q := rankOuterVec (pidOuterClass n t) z
        if q < innerPIDSpaceCard n t then
          (List.range (d + 1)).findSome? fun δ ↦ (permList n).find? fun μ' ↦
            decide (extractLowSubseq (n + (7 * t - 1) - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
              innerPIDSyndrome n t μ' = pidSyndromeOfIdx n t q ∧
              y ∈ pidDescendantsExact d (interleavePerm z μ'))
        else none := by rfl

private lemma eq_of_same_innerSyndrome_interleave {n r t d : ℕ} (ht : 1 ≤ t) (ht1 : t + 1 ≤ n)
    (hd : d ≤ t) {z z' : Fin r → Fin (n + 1)} {μ' μ : Equiv.Perm (Fin n)}
    {y : Equiv.Perm (Fin (n + r - d))} (hsyn : innerPIDSyndrome n t μ' = innerPIDSyndrome n t μ)
    (hμ' : y ∈ pidDescendantsExact d (interleavePerm z μ'))
    (hμ : y ∈ pidDescendantsExact d (interleavePerm z' μ)) : μ' = μ := by
  obtain ⟨w, hw', hw⟩ := common_pid_descendant_of_interleave hd hμ' hμ
  by_contra hne
  exact Finset.disjoint_left.mp
    ((isPIDCode_iff.mp (innerPIDSyndrome_fiber_isPIDCode ht ht1 (innerPIDSyndrome n t μ)))
      μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn⟩)
      μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne) hw' hw

/-- Exact message uniqueness from a shared `d`-PID descendant (`thm:main-systematic-pid`). -/
theorem systematicPIDEnc_eq_of_common_descendant {n t d : ℕ} (ht : 1 ≤ t)
    (hn : systematicPIDThreshold t ≤ n) (hd : d ≤ t) {μ ν : Equiv.Perm (Fin n)}
    {y : Equiv.Perm (Fin (n + (7 * t - 1) - d))}
    (hμ : y ∈ pidDescendantsExact d (systematicPIDEnc n t μ))
    (hν : y ∈ pidDescendantsExact d (systematicPIDEnc n t ν)) : μ = ν := by
  have ht1 : t + 1 ≤ n := t_add_one_le_of_threshold hn
  rw [systematicPIDEnc_def] at hμ hν
  have hzμ := systematicPIDOuterVec_mem ht hn μ; have hzν := systematicPIDOuterVec_mem ht hn ν
  have hz : systematicPIDOuterVec n t μ = systematicPIDOuterVec n t ν := by
    by_contra hne; rw [pidOuterClass_def] at hzμ hzν
    exact Finset.disjoint_left.mp (outerCodeClass_disjoint (by omega) hzμ hzν hne)
      (thetaProj_mem_projectedOuterSet hd _ μ hμ) (thetaProj_mem_projectedOuterSet hd _ ν hν)
  have hsyn : innerPIDSyndrome n t μ = innerPIDSyndrome n t ν :=
    pidSyndromeIdx_injective (by omega) <| by
      rw [← rankOuterVec_systematicPIDOuterVec ht hn μ,
        ← rankOuterVec_systematicPIDOuterVec ht hn ν, hz]
  exact eq_of_same_innerSyndrome_interleave ht ht1 hd hsyn hμ hν

/-- **Exact Recovery of `systematicPIDDec`** (`con:full-systematic-pid-decoder`): for $t \ge 1$,
$n \ge n_0(t)$, $d \le t$, and any $d$-PID descendant $y$ of the encoded codeword for $\mu$,
the decoder uniquely recovers `some μ`. -/
theorem systematicPIDDec_eq_some {n t d : ℕ} (ht : 1 ≤ t) (hn : systematicPIDThreshold t ≤ n)
    (hd : d ≤ t) (μ : Equiv.Perm (Fin n)) {y : Equiv.Perm (Fin (n + (7 * t - 1) - d))}
    (hy : y ∈ pidDescendantsExact d (systematicPIDEnc n t μ)) :
    systematicPIDDec n t d y = some μ := by
  have ht1 : t + 1 ≤ n := t_add_one_le_of_threshold hn
  set z := systematicPIDOuterVec n t μ
  have hy_int : y ∈ pidDescendantsExact d (interleavePerm z μ) :=
    systematicPIDEnc_def n t μ ▸ hy
  have hz_mem := systematicPIDOuterVec_mem ht hn μ
  have hlookup : outerDictLookup t (pidOuterClass n t) (thetaProj n y) = some z := by
    rw [pidOuterClass_def] at hz_mem ⊢
    exact outerDictLookup_outerCodeClass_eq_some (by omega) hz_mem
      (thetaProj_mem_projectedOuterSet hd z μ hy_int)
  have hrank := rankOuterVec_systematicPIDOuterVec ht hn μ
  have hq_lt : rankOuterVec (pidOuterClass n t) z < innerPIDSpaceCard n t :=
    hrank ▸ pidSyndromeIdx_lt (by omega) _
  have hγ : pidSyndromeOfIdx n t (rankOuterVec (pidOuterClass n t) z) = innerPIDSyndrome n t μ :=
    hrank ▸ pidSyndromeOfIdx_pidSyndromeIdx (by omega) _
  let f : ℕ → Option (Equiv.Perm (Fin n)) := fun δ ↦ (permList n).find? fun μ' ↦
    decide (extractLowSubseq (n + (7 * t - 1) - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
      innerPIDSyndrome n t μ' = innerPIDSyndrome n t μ ∧
      y ∈ pidDescendantsExact d (interleavePerm z μ'))
  rw [systematicPIDDec_def, hlookup]; simp only [hq_lt, ↓reduceIte, hγ]
  change (List.range (d + 1)).findSome? f = some μ
  obtain ⟨I, hI, hIeq⟩ := mem_pidDescendantsExact_iff.mp hy_int
  set δ₀ := I.card - (deletedMarkers z I).card
  have hδ₀_lt : δ₀ < d + 1 := by omega
  have hxδ₀ : extractLowSubseq (n + (7 * t - 1) - d) (n - δ₀) y ∈ pidDescendantsExact δ₀ μ :=
    extractLowSubseq_mem_pidDescendantsExact_of_interleave z μ hI hIeq le_rfl
      (card_survivingData_eq z I).2
  obtain ⟨μ₀, hμ₀⟩ := Option.isSome_iff_exists.mp (show (f δ₀).isSome = true from
    List.find?_isSome.mpr ⟨μ, mem_permList n μ, by simp [hxδ₀, hy_int]⟩)
  obtain ⟨μ', hμ'⟩ := Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr
    ⟨δ₀, List.mem_range.mpr hδ₀_lt, hμ₀ ▸ Option.isSome_some⟩)
  obtain ⟨δ, _, hδ'⟩ := List.exists_of_findSome?_eq_some hμ'
  have hprop : extractLowSubseq (n + (7 * t - 1) - d) (n - δ) y ∈ pidDescendantsExact δ μ' ∧
      innerPIDSyndrome n t μ' = innerPIDSyndrome n t μ ∧
      y ∈ pidDescendantsExact d (interleavePerm z μ') := by simpa using List.find?_some hδ'
  rwa [eq_of_same_innerSyndrome_interleave ht ht1 hd hprop.2.1 hprop.2.2 hy_int] at hμ'

/-! ### 6. Main Theorem: Full-Systematic $t$-PID Correcting Code (`thm:main-systematic-pid`) -/

/-- Codebook $\mathcal{C}_{n,t}^{\mathrm{PID}} = \mathrm{im}(\mathrm{Enc}_{n,t}^{\mathrm{PID}})
\subseteq \mathcal{S}_{n + 7t - 1}$ (`thm:main-systematic-pid`). -/
noncomputable def systematicPIDCode (n t : ℕ) : Finset (Equiv.Perm (Fin (n + (7 * t - 1)))) :=
  Finset.univ.image (systematicPIDEnc n t)

lemma systematicPIDCode_def (n t : ℕ) :
    systematicPIDCode n t = Finset.univ.image (systematicPIDEnc n t) := by rfl

/-- **Error Correction of `systematicPIDCode`** (`thm:main-systematic-pid`): for $t \ge 1$ and
$n \ge n_0(t)$, the codebook $\mathcal{C}_{n,t}^{\mathrm{PID}}$ corrects up to $t$ PIDs. -/
theorem systematicPIDCode_isPIDCode {n t : ℕ} (ht : 1 ≤ t)
    (hn : systematicPIDThreshold t ≤ n) : IsPIDCode t (systematicPIDCode n t) := by
  have ht1 : t + 1 ≤ n := t_add_one_le_of_threshold hn
  rw [isPIDCode_iff]; intro π hπ σ hσ hne; rw [systematicPIDCode_def] at hπ hσ
  obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hπ; obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hσ
  rw [Finset.disjoint_left]; intro p hpμ hpν
  obtain ⟨d₁, hd₁, hlen₁, hy₁⟩ := mem_pidDescendantsLe_iff.mp hpμ
  obtain ⟨d₂, hd₂, hlen₂, hy₂⟩ := mem_pidDescendantsLe_iff.mp hpν
  obtain rfl : d₁ = d₂ := by omega
  exact hne (congrArg (systematicPIDEnc n t)
    (systematicPIDEnc_eq_of_common_descendant ht hn hd₁ hy₁ hy₂))

/-- **Asymptotic Redundancy Bound** (`thm:main-systematic-pid`): for every $t \ge 1$,
$\mathrm{red}(\mathcal{C}_{n,t}^{\mathrm{PID}}) = (7t - 1)\log_2 n + O_t(1)$ for all
$n \ge n_0(t)$. -/
theorem systematicPIDCode_redundancy {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, ∀ n, systematicPIDThreshold t ≤ n →
      |codeRedundancy (n + (7 * t - 1)) (systematicPIDCode n t) -
        ((7 * t - 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤ C := by
  refine ⟨∑ j ∈ Finset.range (7 * t - 1), Real.logb 2 ((j + 2 : ℕ) : ℝ), fun n hn ↦ ?_⟩
  have ht1 : t + 1 ≤ n := t_add_one_le_of_threshold hn
  rw [systematicPIDCode_def,
    codeRedundancy_image_eq_encoderRedundancy (systematicPIDEnc_injective n t)]
  obtain ⟨hlo, hhi⟩ := encoderRedundancy_bounds (n := n) (r := 7 * t - 1) (by omega)
  have hC : 0 ≤ ∑ j ∈ Finset.range (7 * t - 1), Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun j _ ↦
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ j + 2))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Full-Systematic $t$-PID Correcting Code** (`thm:main-systematic-pid`): for every $t \ge 1$,
there exists a constant $C$ depending only on $t$ such that for all $n \ge n_0(t)$:
1. `systematicPIDEnc n t` is full-systematic;
2. `systematicPIDCode n t` corrects up to $t$ PIDs;
3. `systematicPIDDec n t d` uniquely recovers every message $\mu \in \mathcal{S}_n$ after any
   $d \le t$ PIDs;
4. $|\mathrm{red}(\mathcal{C}_{n,t}^{\mathrm{PID}}) - (7t - 1)\log_2 n| \le C$. -/
theorem main_systematic_pid {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, ∀ n, systematicPIDThreshold t ≤ n →
      IsFullSystematic (systematicPIDEnc n t) ∧
      IsPIDCode t (systematicPIDCode n t) ∧
      (∀ d ≤ t, ∀ (μ : Equiv.Perm (Fin n)) (y : Equiv.Perm (Fin (n + (7 * t - 1) - d))),
        y ∈ pidDescendantsExact d (systematicPIDEnc n t μ) →
          systematicPIDDec n t d y = some μ) ∧
      |codeRedundancy (n + (7 * t - 1)) (systematicPIDCode n t) -
        ((7 * t - 1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := systematicPIDCode_redundancy ht
  exact ⟨C, fun n hn ↦
    ⟨isFullSystematic_systematicPIDEnc n t, systematicPIDCode_isPIDCode ht hn,
      fun _ hd μ _ hy ↦ systematicPIDDec_eq_some ht hn hd μ hy, hC n hn⟩⟩

end Papers.arxiv_2609_37578
