module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Kaplansky's problem for unital complex Banach algebras
Lean 4.35.0 and mathlib v4.35.0.
Based on Aznay and Chabbabi, arXiv:2611.26462v1.
Main results in namespace Kaplansky:
* spectral_isometry (Theorem 1.1) and spectrum_preserver (Corollary 1.2)
* kaplansky, kaplansky_weighted, kaplansky_normalized, spectral_inclusion
* proposition_5_2 (including spectrum equality for the quotient by the kernel)
See comparator.json for the list of compared declarations.
Intermediate reductions take estimates as arguments. These estimates are
proved in the second part of the file and discharged in Finish.
-/ 

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 800000
noncomputable section

/-! ## Base -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B]

/-- The original one-way test. No continuity is assumed. -/
def PreservesUnits (T : A →ₗ[ℂ] B) : Prop := ∀ a, IsUnit a → IsUnit (T a)

/-- Jordan homomorphism in the convention of Aznay and Chabbabi. -/
def Jordan (T : A →ₗ[ℂ] B) : Prop := ∀ a, T (a * a) = T a * T a

/-- Jacobson semisimplicity, not Artin-Wedderburn semisimplicity. -/
def JSemisimple (R : Type*) [Ring R] : Prop := Ring.jacobson R = ⊥

def IsSpectralIsometry (T : A →ₗ[ℂ] B) : Prop :=
  ∀ a, spectralRadius ℂ (T a) = spectralRadius ℂ a

/-- Exact statement of Theorem 1.1 at this pair of algebras. -/
def Theorem11 (A B : Type*) [NormedRing A] [NormedAlgebra ℂ A] [NormedRing B]
    [NormedAlgebra ℂ B] : Prop :=
  JSemisimple A → JSemisimple B → ∀ T : A →ₗ[ℂ] B, T 1 = 1 →
    Function.Surjective T → IsSpectralIsometry T → Function.Bijective T ∧ Jordan T

end Kaplansky

/-! ## Radius -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

def rad (a : A) : ℝ := (spectralRadius ℂ a).toReal

lemma rad_nonneg (a : A) : 0 ≤ rad a := ENNReal.toReal_nonneg

lemma attain (a : A) : ∃ z ∈ spectrum ℂ a, ‖z‖ = rad a := by
  obtain ⟨z,h,e⟩ := spectrum.exists_nnnorm_eq_spectralRadius a
  exact ⟨z, h, by rw [rad, ← e, ENNReal.coe_toReal]; rfl⟩

lemma le_rad {a : A} {z : ℂ} (h : z ∈ spectrum ℂ a) : ‖z‖ ≤ rad a := by
  have ha := spectralRadius_le_nnnorm (𝕜 := ℂ) a
  have hz : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z h le_rfl
  simpa [rad] using ENNReal.toReal_mono (ne_of_lt (ha.trans_lt (by simp))) hz

lemma rad_le_norm (x : A) : rad x ≤ ‖x‖ := by
  obtain ⟨z,h,e⟩ := attain x
  exact e.symm.le.trans (spectrum.norm_le_norm_of_mem h)

lemma rad_mono {a : A} {b : B} (h : spectrum ℂ a ⊆ spectrum ℂ b) : rad a ≤ rad b := by
  obtain ⟨z,hz,e⟩ := attain a
  exact e.symm.le.trans (le_rad (h hz))

lemma ofReal_rad (a : A) : ENNReal.ofReal (rad a) = spectralRadius ℂ a := by
  apply ENNReal.ofReal_toReal
  exact ne_of_lt ((spectralRadius_le_nnnorm a).trans_lt (by simp))

lemma rad_pow (a : A) (n : ℕ) : rad (a ^ n) = rad a ^ n := by
  apply le_antisymm
  · obtain ⟨z,hz,e⟩ := attain (a ^ n)
    rw [spectrum.map_pow] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [← e, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_rad hx) _
  · obtain ⟨x,hx,e⟩ := attain a
    rw [← e, ← norm_pow]
    exact le_rad (spectrum.pow_mem_pow a n hx)

lemma rad_smul (t : ℂ) (a : A) : rad (t • a) = ‖t‖ * rad a := by
  have hs := spectrum.smul_eq_smul t a (spectrum.nonempty a)
  apply le_antisymm
  · obtain ⟨z,hz,e⟩ := attain (t • a)
    rw [hs] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [← e]
    change ‖t * x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_rad hx) (norm_nonneg _)
  · obtain ⟨x,hx,e⟩ := attain a
    rw [← e, ← norm_mul]
    apply le_rad
    rw [hs]
    exact ⟨x,hx,rfl⟩

theorem small_power {a : A} {r : ℝ} (h : rad a < r) :
    ∃ n : ℕ, 0 < n ∧ ‖a ^ n‖ < r ^ n := by
  have hr := lt_of_le_of_lt (rad_nonneg a) h
  have hl := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  rw [← ofReal_rad] at hl
  obtain ⟨n, hn, hn'⟩ := ((hl.eventually
    (gt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hr).mpr h))).and (eventually_gt_atTop 0)).exists
  have hn1 := (ENNReal.ofReal_lt_ofReal_iff hr).mp hn
  rw [one_div] at hn1
  have hh := pow_lt_pow_left₀ hn1 (Real.rpow_nonneg (norm_nonneg _) _) hn'.ne'
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) hn'.ne'] at hh
  exact ⟨n,hn',hh⟩

lemma upper_rad {a : A} {r : ℝ} (h : rad a < r) :
    ∀ᶠ b in 𝓝 a, rad b < r := by
  obtain ⟨n,_,hn⟩ := small_power h
  filter_upwards [((continuous_id.pow n).norm.continuousAt (gt_mem_nhds hn))] with b hb
  apply lt_of_pow_lt_pow_left₀ n ((rad_nonneg a).trans h.le)
  rw [← rad_pow]
  exact (rad_le_norm _).trans_lt hb

/-- A common power works uniformly on a compact set of algebra elements. -/
lemma uniform_power {s : Set A} (hs : IsCompact s) {r : ℝ} (h : ∀ a ∈ s, rad a < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ s, ‖a ^ n‖ < r ^ n := by
  apply IsCompact.induction_on hs (p := fun s => ∃ n : ℕ, 0 < n ∧ ∀ a ∈ s, ‖a ^ n‖ < r ^ n)
  · exact ⟨1,by decide,by simp⟩
  · rintro s t sub ⟨n,hn,H⟩
    exact ⟨n,hn,fun a ha => H a (sub ha)⟩
  · rintro s t ⟨n,hn,H⟩ ⟨m,hm,G⟩
    refine ⟨n*m, Nat.mul_pos hn hm, fun a ha => ?_⟩
    rcases ha with ha|ha
    · rw [pow_mul,pow_mul]
      exact (norm_pow_le _ _).trans_lt (pow_lt_pow_left₀ (H a ha) (norm_nonneg _) hm.ne')
    · rw [Nat.mul_comm, pow_mul,pow_mul]
      exact (norm_pow_le _ _).trans_lt (pow_lt_pow_left₀ (G a ha) (norm_nonneg _) hn.ne')
  · intro a ha
    obtain ⟨n,hn,H⟩ := small_power (h a ha)
    exact ⟨{b : A | ‖b^n‖ < r^n}, mem_nhdsWithin_of_mem_nhds
      ((continuous_id.pow n).norm.continuousAt (gt_mem_nhds H)), n,hn, fun _ hb => hb⟩

lemma rad_max {f : ℂ → A} {s : Set ℂ} (hs : IsCompact s)
    (hf : DifferentiableOn ℂ f s) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ z ∈ frontier s, rad (f z) ≤ r) {z : ℂ} (hz : z ∈ s) :
    rad (f z) ≤ r := by
  by_contra! h
  obtain ⟨c,hc,hcz⟩ := exists_between h
  have hs' : frontier s ⊆ s := hs.isClosed.frontier_subset
  have H := (hs.of_isClosed_subset isClosed_frontier hs').image_of_continuousOn
    (hf.continuousOn.mono hs')
  obtain ⟨n,hn,Hn⟩ := uniform_power H (r := c) (by
    rintro _ ⟨w, hw, rfl⟩; exact (hb w hw).trans_lt hc)
  have hd : DifferentiableOn ℂ (f ^ n) (closure s) := by
    rw [hs.isClosed.closure_eq]; exact hf.pow n
  have hnorm := Complex.norm_le_of_forall_mem_frontier_norm_le hs.isBounded
    hd.diffContOnCl (C := c ^ n) (fun w hw => (Hn _ ⟨w,hw,rfl⟩).le) (subset_closure hz)
  have hl := pow_lt_pow_left₀ hcz (hr.trans hc.le) hn.ne'
  rw [← rad_pow] at hl
  exact (hl.trans_le (rad_le_norm _)).not_ge hnorm
end Kaplansky

/-! ## Annulus -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- A power-and-annulus argument. Only the two boundary circles have to be
controlled. The function itself can depend on the outer radius. -/
theorem annulus_compare {a c M δ : ℝ} (hc : 0 ≤ c) (_hM : 0 ≤ M) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (h : ∀ R : ℝ, 1 ≤ R → ∃ f : ℂ → A, Differentiable ℂ f ∧ rad (f 1) = a ∧
      (∀ z : ℂ, ‖z‖ = δ → rad (f z) ≤ c) ∧ (∀ z : ℂ, ‖z‖ = R → rad (f z) ≤ M)) :
    a ≤ c := by
  by_contra! hca
  have ha := hc.trans_lt hca
  obtain ⟨b,hcb,hba⟩ := exists_between hca
  have hb := hc.trans_lt hcb
  obtain ⟨n,hn,hn0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hc hb.le) ((div_lt_one hb).2 hcb)).eventually
    (gt_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  change (c/b)^n < δ at hn
  rw [div_pow, div_lt_iff₀ (pow_pos hb _)] at hn
  let R := max 1 (M^n / b^n)
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hMR : M^n ≤ R*b^n := (div_le_iff₀ (pow_pos hb _)).mp (le_max_right _ _)
  obtain ⟨f,hf,he,hi,ho⟩ := h R hR
  let s := closedBall (0 : ℂ) R ∩ (ball (0 : ℂ) δ)ᶜ
  have hs : IsCompact s := (isCompact_closedBall _ _).diff isOpen_ball
  have hs1 : (1 : ℂ) ∈ s := by
    constructor
    · simpa [mem_closedBall] using hR
    · simpa [mem_ball] using hδ1
  have hne : ∀ z ∈ s, z ≠ 0 := by
    rintro z hz rfl; exact hz.2 (mem_ball_self hδ)
  let g : ℂ → A := fun z => z⁻¹ • (f z)^n
  have hd : DifferentiableOn ℂ g s :=
    (differentiableOn_id.inv hne).fun_smul (hf.differentiableOn.pow n)
  have hbound : ∀ z ∈ frontier s, rad (g z) ≤ b^n := by
    intro z hz
    dsimp [g]
    rw [rad_smul, norm_inv, rad_pow]
    rcases frontier_inter_subset _ _ hz with h1|h1
    · have h2 := mem_sphere.mp (frontier_closedBall_subset_sphere h1.1)
      rw [dist_zero_right] at h2
      rw [h2,inv_mul_le_iff₀ hR0]
      exact (pow_le_pow_left₀ (rad_nonneg _) (ho z h2) n).trans hMR
    · have h2 := h1.2
      rw [frontier_compl] at h2
      have h3 := mem_sphere.mp (frontier_ball_subset_sphere h2)
      rw [dist_zero_right] at h3
      rw [h3,inv_mul_le_iff₀ hδ]
      exact (pow_le_pow_left₀ (rad_nonneg _) (hi z h3) n).trans hn.le
  have last := rad_max hs hd (pow_nonneg hb.le n) hbound hs1
  exact (pow_lt_pow_left₀ hba hb.le hn0.ne').not_ge (by simpa [g,rad_pow,he] using last)

lemma entire_step {f : ℂ → A} (hf : Differentiable ℂ f)
    {M : ℝ} (hm : ∀ z, rad (f z) ≤ M) : rad (f 1) ≤ rad (f 0) := by
  by_contra! h
  obtain ⟨c,hc,hca⟩ := exists_between h
  apply hca.not_ge
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuous.continuousAt.eventually (upper_rad hc))
  let δ := min (d/2) 1
  have hp : 0 < δ := lt_min (by positivity) zero_lt_one
  have hlt : δ < d := (min_le_left _ _).trans_lt (by linarith)
  apply annulus_compare (A := A) ((rad_nonneg _).trans hc.le)
    ((rad_nonneg _).trans (hm 0)) hp (min_le_right _ _)
  intro R _
  refine ⟨f,hf,rfl,?_,fun z _ => hm z⟩
  intro z hz
  exact (H (by rw [dist_zero_right,hz]; exact hlt)).le

/-- Vesentini–Liouville in the form needed for the two exponential families. -/
theorem entire_rad {f : ℂ → A} (hf : Differentiable ℂ f)
    {M : ℝ} (hm : ∀ z, rad (f z) ≤ M) (s t : ℂ) : rad (f s) = rad (f t) := by
  suffices hh : ∀ a b : ℂ, rad (f a) ≤ rad (f b) from le_antisymm (hh s t) (hh t s)
  intro a b
  have e := entire_step (f := fun z => f (b + z * (a-b)))
    (hf.comp (by fun_prop)) (M := M) (fun _ => hm _)
  simpa [show b + (a - b) = a by abel] using e
end Kaplansky

/-! ## Radical -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

lemma inv_unit {G : Type*} [MonoidWithZero G] {x : G} (h : IsUnit x) :
    IsUnit (Ring.inverse x) := by
  rw [Ring.inverse_of_isUnit h]; exact Units.isUnit _

lemma belongs {R : Type*} [Ring R] {a : R} (h : ∀ b : R, IsUnit (1 - b*a)) :
    a ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨z,hz⟩ := (h (-y)).exists_left_inv
  refine ⟨z, Ideal.mem_bot.mpr ?_⟩
  rw [neg_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, add_comm] at hz
  exact sub_eq_zero.mpr hz

lemma js_zero {R : Type*} [Ring R] (ss : JSemisimple R) {a : R}
    (h : a ∈ Ring.jacobson R) : a = 0 := by
  rw [show Ring.jacobson R = ⊥ from ss] at h
  exact Ideal.mem_bot.mp h

lemma norm_small_unit {x : A} (h : rad x < 1) : IsUnit (1 - x) := by
  have ha : (1 : ℂ) ∉ spectrum ℂ x := fun hm => h.not_ge (by simpa using le_rad hm)
  simpa using spectrum.notMem_iff.mp ha

lemma rad_nonpos_of_units {x : A} (h : ∀ t : ℂ, IsUnit (1 - t • x)) :
    rad x ≤ 0 := by
  obtain ⟨z,hz,eq⟩ := attain x
  by_cases hn : z = 0
  · rw [← eq, hn, norm_zero]
  have hu := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ A)).mul (h z⁻¹)
  rw [mul_sub, mul_one, ← Algebra.smul_def, smul_inv_smul₀ hn] at hu
  exact (spectrum.mem_iff.mp hz hu).elim

/-- Zemánek's criterion in a form that also handles spectral contractions. -/
theorem zemanek {a : A} (h : ∀ x : A, ∀ t : ℂ, rad (x + t • a) ≤ rad x) :
    a ∈ Ring.jacobson A := by
  have local_bound : ∀ᶠ u in 𝓝 (1 : A), rad (u * a) ≤ 0 := by
    have H : ContinuousAt (fun u : A => 1 - Ring.inverse u) 1 :=
      continuousAt_const.sub (NormedRing.inverse_continuousAt (1 : Aˣ))
    have L : ∀ᶠ u in 𝓝 (1 : A), ‖1 - Ring.inverse u‖ < 1 :=
      H.norm.eventually (gt_mem_nhds (by simp))
    filter_upwards [L, Units.isOpen.mem_nhds (show (1:A) ∈ {x : A | IsUnit x} from isUnit_one)]
      with u hu hou
    apply rad_nonpos_of_units
    intro t
    have hv := norm_small_unit ((h (1 - Ring.inverse u) t).trans_lt
       ((rad_le_norm _).trans_lt hu))
    have E : u * (1 - (1 - Ring.inverse u + t • a)) = 1 - t • (u*a) := by
      rw [← sub_sub, sub_sub_cancel, mul_sub, Ring.mul_inverse_cancel _ hou, mul_smul_comm]
    rw [← E]
    exact IsUnit.mul hou hv
  apply belongs
  intro b
  have cont : Tendsto (fun z : ℂ => 1 + z • b) (𝓝 0) (𝓝 (1:A)) := by
    have H : Continuous (fun z : ℂ => (1:A) + z • b) := by fun_prop
    simpa using H.tendsto 0
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp (cont.eventually local_bound)
  let R := (d/2)⁻¹
  have hr : 0 < R := by unfold R; positivity
  let f : ℂ → A := fun z => (z • (1:A) + b) * a
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hm : ∀ z ∈ frontier (closedBall (0:ℂ) R), rad (f z) ≤ 0 := by
    intro z hz
    have hn := mem_sphere.mp (frontier_closedBall_subset_sphere hz)
    rw [dist_zero_right] at hn
    have hnz : z ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
    have he : f z = z • ((1 + z⁻¹ • b) * a) := by
      rw [← smul_mul_assoc, smul_add, smul_inv_smul₀ hnz]
    rw [he, rad_smul]
    apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    apply H
    rw [dist_zero_right, norm_inv, hn]
    unfold R
    rw [inv_inv]; linarith
  have hz := rad_max (isCompact_closedBall _ _) hf.differentiableOn le_rfl hm
    (mem_closedBall_self hr.le)
  exact norm_small_unit (lt_of_le_of_lt (by simpa [f] using hz : rad (b*a) ≤ 0) zero_lt_one)

lemma js_test (ss : JSemisimple A) {a : A}
    (h : ∀ x : A, ∀ t : ℂ, rad (x + t • a) ≤ rad x) : a = 0 :=
  js_zero ss (zemanek h)

theorem isometry_injective (ss : JSemisimple A) (T : A →ₗ[ℂ] B)
    (hi : IsSpectralIsometry T) : Function.Injective T := by
  intro x y he
  apply sub_eq_zero.mp
  apply js_test ss
  intro b t
  unfold rad
  rw [← hi, map_add, map_smul, map_sub, he, sub_self, smul_zero, add_zero, hi]

lemma inverse_in_rad {R : Type*} [Ring R] {x : R} (h : x ∈ Ring.jacobson R) :
    IsUnit (1 - x) := by
  have hl : ∀ b ∈ Ring.jacobson R, ∃ c : R, c * (1 - b) = 1 := by
    intro b hb
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hb
    obtain ⟨c,hc⟩ := hb (-1)
    rw [Ideal.mem_bot, sub_eq_zero, mul_neg_one, neg_mul, add_comm, ← sub_eq_add_neg] at hc
    exact ⟨c, by rw [mul_sub, mul_one, hc]⟩
  obtain ⟨c,hc⟩ := hl x h
  have he : 1 - -(c*x) = c := by
    rw [mul_sub, mul_one] at hc
    rw [sub_neg_eq_add, ← hc, sub_add_cancel]
  obtain ⟨d,hd⟩ := hl _ ((Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left c h))
  rw [he] at hd
  have hdc : d = 1 - x := by
    calc
      d = d * (c * (1 - x)) := by rw [hc, mul_one]
      _ = 1 - x := by rw [← mul_assoc, hd, one_mul]
  rw [hdc] at hd
  exact ⟨⟨1-x,c,hd,hc⟩,rfl⟩

lemma rad_jac {a : A} (h : a ∈ Ring.jacobson A) : rad a ≤ 0 := by
  apply rad_nonpos_of_units
  intro t
  rw [Algebra.smul_def]
  exact inverse_in_rad ((Ring.jacobson A).mul_mem_left _ h)

end Kaplansky

/-! ## Automatic -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

lemma spectrum_sub_of_unital {T : A →ₗ[ℂ] B} (h1 : T 1 = 1) (hu : PreservesUnits T)
    (x : A) : spectrum ℂ (T x) ⊆ spectrum ℂ x := by
  intro z hz
  by_contra hn
  have H := hu _ (spectrum.notMem_iff.mp hn)
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1,
    ← Algebra.algebraMap_eq_smul_one] at H
  exact spectrum.mem_iff.mp hz H

lemma rad_map {T : A →ₗ[ℂ] B} (h1 : T 1 = 1) (hu : PreservesUnits T)
    (x : A) : rad (T x) ≤ rad x := rad_mono (spectrum_sub_of_unital h1 hu x)

lemma rad_add_jac {a : A} (ha : a ∈ Ring.jacobson A) (x : A) (z : ℂ) :
    rad (x + z • a) ≤ rad x := by
  apply rad_mono
  intro t ht
  by_contra hn
  let y := algebraMap ℂ A t - x
  have hy : IsUnit y := spectrum.notMem_iff.mp hn
  have hm : z • a ∈ Ring.jacobson A := by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha
  have h := hy.mul (inverse_in_rad ((Ring.jacobson A).mul_mem_left (Ring.inverse y) hm))
  rw [mul_sub,mul_one,← mul_assoc,Ring.mul_inverse_cancel _ hy,one_mul] at h
  apply spectrum.mem_iff.mp ht
  rw [← sub_sub]; exact h

theorem kills_radical (ss : JSemisimple B) {T : A →ₗ[ℂ] B} (hs : Function.Surjective T)
    (hr : ∀ x, rad (T x) ≤ rad x) {a : A} (ha : a ∈ Ring.jacobson A) : T a = 0 := by
  apply js_test ss
  intro b t
  obtain ⟨x,rfl⟩ := hs b
  have H := entire_rad (f := fun z : ℂ => T x + z • T a)
    (by fun_prop) (M := rad x) (fun z => by
      rw [← map_smul,← map_add]
      exact (hr _).trans (rad_add_jac ha x z)) t 0
  simpa using H.le

/-- Aupetit's separating-space inequality, with spectral bound one. -/
theorem separating_inequality {T : A →ₗ[ℂ] B} (hr : ∀ x, rad (T x) ≤ rad x)
    {u : ℕ → A} {y : B} (hu : Tendsto u atTop (𝓝 0)) (hy : Tendsto (T ∘ u) atTop (𝓝 y))
    (x : A) : rad (T x) ≤ rad (T x + y) := by
  by_contra! h
  obtain ⟨c,hc,hca⟩ := exists_between h
  have cont : Continuous (fun p : ℂ × B => T x + (1 - p.1) • p.2) := by fun_prop
  have L : ∀ᶠ p : ℂ × B in 𝓝 (0,y), rad (T x + (1 - p.1) • p.2) < c :=
    (cont.tendsto (0,y)).eventually (upper_rad (by simpa using hc))
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp L
  let δ := min (d/2) 1
  have hp : 0 < δ := lt_min (by positivity) zero_lt_one
  have hlt : δ < d := (min_le_left _ _).trans_lt (by linarith)
  apply hca.not_ge
  apply annulus_compare (A := B) ((rad_nonneg _).trans hc.le)
    (M := ‖x‖+1) (by positivity) hp (min_le_right _ _)
  intro R hR
  have hRp : 0 < 1 + R := by linarith
  obtain ⟨j,hj,hj'⟩ := ((hy.eventually (Metric.ball_mem_nhds y hd)).and
    (hu.eventually (Metric.ball_mem_nhds 0 (show 0 < 1/(1+R) by positivity)))).exists
  refine ⟨fun z : ℂ => T x + (1-z) • T (u j),by fun_prop,by simp,?_,?_⟩
  · intro z hz
    apply (H (y := (z,T (u j))) ?_).le
    rw [Prod.dist_eq, dist_zero_right, hz]
    exact max_lt hlt hj
  · intro z hz
    dsimp only
    rw [← map_smul, ← map_add]
    refine (hr _).trans ((rad_le_norm _).trans ((norm_add_le _ _).trans ?_))
    apply add_le_add_right
    rw [norm_smul]
    have hn := norm_sub_le (1:ℂ) z
    rw [norm_one,hz] at hn
    rw [dist_zero_right] at hj'
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
      ((le_div_iff₀' hRp).mp hj'.le)

theorem automatic_continuity (ss : JSemisimple B) {T : A →ₗ[ℂ] B}
    (hs : Function.Surjective T) (hr : ∀ x, rad (T x) ≤ rad x) : Continuous T := by
  apply T.continuous_of_seq_closed_graph
  intro u x y hu hy
  apply sub_eq_zero.mp
  apply js_test ss
  intro b t
  obtain ⟨w,hw⟩ := hs (b + t • (y - T x))
  have hz : Tendsto (fun n => (-t) • (u n - x)) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := x))).const_smul (-t)
  have hy' : Tendsto (T ∘ (fun n => (-t) • (u n - x))) atTop (𝓝 ((-t) • (y - T x))) := by
    simpa only [Function.comp_def, map_smul, map_sub] using
      (hy.sub (tendsto_const_nhds (x := T x))).const_smul (-t)
  have H := separating_inequality hr hz hy' w
  rw [hw,neg_smul,add_neg_cancel_right] at H
  exact H
end Kaplansky

/-! ## Twist -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

open NormedSpace

/-- All input hypotheses for the unital implication. -/
structure Input (T : A →ₗ[ℂ] B) : Prop where
  ss : JSemisimple B
  onto : Function.Surjective T
  unit : T 1 = 1
  pres : PreservesUnits T

variable {T : A →ₗ[ℂ] B}
namespace Input

lemma cont (h : Input T) : Continuous T :=
  automatic_continuity h.ss h.onto (rad_map h.unit h.pres)

lemma diff (h : Input T) : Differentiable ℂ T := by
  let L : A →L[ℂ] B := ⟨T, h.cont⟩
  exact L.differentiable

lemma deriv (h : Input T) {g : ℂ → A} {d : A} (hg : HasDerivAt g d 0) :
    HasDerivAt (fun z => T (g z)) (T d) 0 := by
  let L : A →L[ℂ] B := ⟨T, h.cont⟩
  exact L.hasFDerivAt.comp_hasDerivAt 0 hg

lemma unit_exponential (x : A) : IsUnit (exp x) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact NormedSpace.isUnit_exp x

lemma exp_unit (h : Input T) (a : A) (z : ℂ) : IsUnit (T (exp (z • a))) :=
  h.pres _ (unit_exponential _)

lemma inv_diff (h : Input T) (a : A) :
    Differentiable ℂ (fun z : ℂ => Ring.inverse (T (exp (z • a)))) := by
  intro z
  exact (differentiableAt_inverse (𝕜 := ℂ) (h.exp_unit a z)).comp z
    ((h.diff.comp (differentiable_exp_smul_const ℂ a)) z)

lemma exp_deriv (a : A) : HasDerivAt (fun z : ℂ => exp (z • a)) a 0 := by
  simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const a (0:ℂ)

lemma inv_deriv (h : Input T) (a : A) :
    HasDerivAt (fun z : ℂ => Ring.inverse (T (exp (z • a)))) (-T a) 0 := by
  have H : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℂ B 1 1)) (T (exp ((0:ℂ) • a))) := by
    simpa [h.unit] using hasFDerivAt_ringInverse (𝕜 := ℂ) (1:Bˣ)
  simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using
    H.comp_hasDerivAt 0 (h.deriv (exp_deriv a))

end Input

def leftTwist (T : A →ₗ[ℂ] B) (a : A) (z : ℂ) : A →ₗ[ℂ] B :=
  (LinearMap.mulLeft ℂ (Ring.inverse (T (exp (z • a))))).comp
    (T.comp (LinearMap.mulLeft ℂ (exp (z • a))))

def rightTwist (T : A →ₗ[ℂ] B) (a : A) (z : ℂ) : A →ₗ[ℂ] B :=
  (LinearMap.mulRight ℂ (Ring.inverse (T (exp (z • a))))).comp
    (T.comp (LinearMap.mulRight ℂ (exp (z • a))))

lemma left_apply (a x : A) (z : ℂ) : leftTwist T a z x =
    Ring.inverse (T (exp (z • a))) * T (exp (z • a) * x) := rfl
lemma right_apply (a x : A) (z : ℂ) : rightTwist T a z x =
    T (x * exp (z • a)) * Ring.inverse (T (exp (z • a))) := rfl

namespace Input
lemma left (h : Input T) (a : A) (z : ℂ) : Input (leftTwist T a z) := by
  let e := exp (z • a)
  have he : IsUnit e := unit_exponential _
  have ht := h.pres e he
  refine ⟨h.ss, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := h.onto (T e * y)
    refine ⟨Ring.inverse e * x, ?_⟩
    change Ring.inverse (T e) * T (e * (Ring.inverse e * x)) = y
    rw [← mul_assoc, Ring.mul_inverse_cancel _ he, one_mul, hx, ← mul_assoc,
        Ring.inverse_mul_cancel _ ht, one_mul]
  · change Ring.inverse (T e) * T (e * 1) = 1
    rw [mul_one, Ring.inverse_mul_cancel _ ht]
  · intro x hx
    exact (inv_unit ht).mul (h.pres _ (he.mul hx))

lemma right (h : Input T) (a : A) (z : ℂ) : Input (rightTwist T a z) := by
  let e := exp (z • a)
  have he : IsUnit e := unit_exponential _
  have ht := h.pres e he
  refine ⟨h.ss, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := h.onto (y * T e)
    refine ⟨x * Ring.inverse e, ?_⟩
    change T (x * Ring.inverse e * e) * Ring.inverse (T e) = y
    rw [mul_assoc, Ring.inverse_mul_cancel _ he, mul_one, hx, mul_assoc,
        Ring.mul_inverse_cancel _ ht, mul_one]
  · change T (1 * e) * Ring.inverse (T e) = 1
    rw [one_mul, Ring.mul_inverse_cancel _ ht]
  · intro x hx
    exact (h.pres _ (hx.mul he)).mul (inv_unit ht)

lemma left_rad (h : Input T) (a x : A) (z : ℂ) : rad (leftTwist T a z x) = rad (T x) := by
  have d : Differentiable ℂ (fun z : ℂ => leftTwist T a z x) :=
    (h.inv_diff a).mul (h.diff.comp ((differentiable_exp_smul_const ℂ a).mul
      (differentiable_const x)))
  have eq := entire_rad d (M := rad x)
    (fun z => rad_map (h.left a z).unit (h.left a z).pres x) z 0
  simpa only [left_apply, zero_smul, exp_zero, h.unit, Ring.inverse_one, one_mul] using eq

lemma right_rad (h : Input T) (a x : A) (z : ℂ) : rad (rightTwist T a z x) = rad (T x) := by
  have d : Differentiable ℂ (fun z : ℂ => rightTwist T a z x) :=
    (h.diff.comp ((differentiable_const x).mul
      (differentiable_exp_smul_const ℂ a))).mul (h.inv_diff a)
  have eq := entire_rad d (M := rad x)
    (fun z => rad_map (h.right a z).unit (h.right a z).pres x) z 0
  simpa only [right_apply, zero_smul, exp_zero, h.unit, Ring.inverse_one, mul_one] using eq

lemma left_deriv (h : Input T) (a x : A) :
    HasDerivAt (fun z => leftTwist T a z x) (T (a*x) - T a * T x) 0 := by
  simpa only [left_apply, zero_smul, exp_zero, h.unit, Ring.inverse_one, one_mul,
    neg_mul, neg_add_eq_sub] using
    (h.inv_deriv a).fun_mul (h.deriv ((exp_deriv a).mul_const x))

lemma right_deriv (h : Input T) (a x : A) :
    HasDerivAt (fun z => rightTwist T a z x) (T (x*a) - T x * T a) 0 := by
  simpa only [right_apply, zero_smul, exp_zero, h.unit, Ring.inverse_one, mul_one,
    mul_neg, sub_eq_add_neg] using
    (h.deriv ((exp_deriv a).const_mul x)).fun_mul (h.inv_deriv a)

end Input
end Kaplansky

/-! ## Descent -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T U : A →ₗ[ℂ] B}

/-- Equal radii on a shared domain force inclusion of kernels when the first
map is onto the semisimple range. -/
lemma kill_of_same_rad (h : Input U) (eq : ∀ x, rad (U x) = rad (T x))
    {k : A} (hk : T k = 0) : U k = 0 := by
  apply js_test h.ss
  intro b z
  obtain ⟨x,rfl⟩ := h.onto b
  rw [← map_smul, ← map_add, eq, map_add, map_smul, hk, smul_zero, add_zero, eq]

namespace Input

/-- Neither kernel ideal property needs Theorem 1.1. -/
theorem ideal (h : Input T) {k : A} (hk : T k = 0) (a : A) :
    T (a * k) = 0 ∧ T (k * a) = 0 := by
  constructor
  · have H : (fun z => leftTwist T a z k) = fun _ => 0 :=
      funext fun z => kill_of_same_rad (h.left a z) (fun x => h.left_rad a x z) hk
    have d := h.left_deriv a k
    rw [H, hk, mul_zero, sub_zero] at d
    exact d.unique (hasDerivAt_const _ _)
  · have H : (fun z => rightTwist T a z k) = fun _ => 0 :=
      funext fun z => kill_of_same_rad (h.right a z) (fun x => h.right_rad a x z) hk
    have d := h.right_deriv a k
    rw [H, hk, zero_mul, sub_zero] at d
    exact d.unique (hasDerivAt_const _ _)

lemma congr_mul (h : Input T) {a b c d : A} (hab : T a = T b) (hcd : T c = T d) :
    T (a*c) = T (b*d) := by
  have H := (h.ideal (k := a-b) (by rw [map_sub, hab, sub_self]) c).2
  have G := (h.ideal (k := c-d) (by rw [map_sub, hcd, sub_self]) b).1
  rw [sub_mul, map_sub, sub_eq_zero] at H
  rw [mul_sub, map_sub, sub_eq_zero] at G
  exact H.trans G

lemma section_exists (h : Input T) : ∃ S : B →ₗ[ℂ] A, ∀ b, T (S b) = b := by
  obtain ⟨S,hS⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.onto)
  exact ⟨S, fun b => DFunLike.congr_fun hS b⟩

end Input

/-- Transfer to B via a linear section. No continuity of the section is needed. -/
theorem descend (H : Theorem11 B B) (h : Input U) (hT : Input T)
    (eq : ∀ x, rad (U x) = rad (T x))
    {S : B →ₗ[ℂ] A} (hs : ∀ b, T (S b) = b) : Jordan (U.comp S) := by
  have help (x : A) : U (S (T x)) = U x := by
    have he := kill_of_same_rad h eq (k := S (T x) - x) (by rw [map_sub,hs,sub_self])
    rwa [map_sub,sub_eq_zero] at he
  have one : (U.comp S) 1 = 1 := by
    simpa only [hT.unit, h.unit, LinearMap.comp_apply] using help 1
  have onto : Function.Surjective (U.comp S) := by
    intro b
    obtain ⟨x,rfl⟩ := h.onto b
    exact ⟨T x,help x⟩
  have iso : IsSpectralIsometry (U.comp S) := by
    intro b
    rw [LinearMap.comp_apply, ← ofReal_rad, eq, hs, ofReal_rad]
  exact (H h.ss h.ss _ one onto iso).2

def defect (T : A →ₗ[ℂ] B) (S : B →ₗ[ℂ] A) (u v : B) : B :=
  T (S u * S v) - u * v

lemma differentiate_square (V : ℂ → B →ₗ[ℂ] B) (D : B → B)
    (hv : ∀ z, Jordan (V z)) (h0 : ∀ b, V 0 b = b)
    (hd : ∀ b, HasDerivAt (fun z => V z b) (D b) 0) (x : B) :
    D (x*x) = D x * x + x * D x := by
  have d := hd (x*x)
  have he : (fun z => V z (x*x)) = (fun z => V z x * V z x) := funext fun z => hv z x
  rw [he] at d
  simpa only [h0] using d.unique ((hd x).fun_mul (hd x))

theorem defect_right (H : Theorem11 B B) (h : Input T)
    {S : B →ₗ[ℂ] A} (hs : ∀ b, T (S b) = b) (u x : B) :
    defect T S u (x*x) = defect T S u x * x + x * defect T S u x := by
  apply differentiate_square (fun z => (leftTwist T (S u) z).comp S) (defect T S u)
  · intro z
    exact descend H (h.left _ _) h (fun a => h.left_rad _ a _) hs
  · intro b
    simp [left_apply,h.unit,hs]
  · intro b
    simpa only [defect, hs, LinearMap.comp_apply] using h.left_deriv (S u) (S b)

theorem defect_left (H : Theorem11 B B) (h : Input T)
    {S : B →ₗ[ℂ] A} (hs : ∀ b, T (S b) = b) (x u : B) :
    defect T S (x*x) u = defect T S x u * x + x * defect T S x u := by
  apply differentiate_square (fun z => (rightTwist T (S u) z).comp S) (fun b => defect T S b u)
  · intro z
    exact descend H (h.right _ _) h (fun a => h.right_rad _ a _) hs
  · intro b
    simp [right_apply,h.unit,hs]
  · intro b
    simpa only [defect, hs, LinearMap.comp_apply] using h.right_deriv (S u) (S b)

end Kaplansky

/-! ## Algebraic -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]


/- A purely algebraic alternative to the last part of Proposition 5.2. -/
lemma double_cancel {x y : B} (h : x+x = y+y) : x = y := by
  apply smul_right_injective B (show (2 : ℂ) ≠ 0 from two_ne_zero)
  simpa only [two_smul] using h

lemma semiprime (ss : JSemisimple B) {x : B} (h : ∀ b : B, x*b*x = 0) : x = 0 := by
  apply js_zero ss
  apply belongs
  intro b
  have he : b*x*(b*x) = 0 := by
    calc
      _ = b * (x*b*x) := by noncomm_ring
      _ = 0 := by rw [h, mul_zero]
  have hl : (1-b*x)*(1+b*x) = 1 := by
    rw [sub_mul,one_mul,mul_add,mul_one,he]; abel
  have hr : (1+b*x)*(1-b*x) = 1 := by
    rw [add_mul,one_mul,mul_sub,mul_one,he]; abel
  exact ⟨⟨1-b*x,1+b*x,hl,hr⟩,rfl⟩

structure DefectLaws (F : B → B → B) : Prop where
  addL : ∀ x y z, F (x+y) z = F x z + F y z
  addR : ∀ x y z, F x (y+z) = F x y + F x z
  sqL : ∀ x y, F (x*x) y = F x y * x + x * F x y
  sqR : ∀ x y, F x (y*y) = F x y * y + y * F x y
  assoc : ∀ x y z, (x*y+F x y)*z+F (x*y+F x y) z =
    x*(y*z+F y z)+F x (y*z+F y z)

namespace DefectLaws
variable {F : B → B → B}

lemma polar (h : DefectLaws F) (x y z : B) :
    F (x*y+y*x) z = F x z*y + x*F y z + F y z*x + y*F x z := by
  have E := h.sqL (x+y) z
  rw [show (x+y)*(x+y) = x*x+y*y+(x*y+y*x) by noncomm_ring,
    h.addL, h.addL (x*x), h.sqL, h.sqL, h.addL x] at E
  apply add_left_cancel (a := F x z*x + x*F x z + (F y z*y + y*F y z))
  rw [E]; noncomm_ring

lemma cube (h : DefectLaws F) (x : B) :
    F (x*x*x) x = F x x*x*x + x*F x x*x + x*x*F x x := by
  have e := h.polar (x*x) x x
  rw [← mul_assoc x x x, h.addL, h.sqL] at e
  apply double_cancel
  rw [e]; noncomm_ring

lemma commute_cross (h : DefectLaws F) (x y : B) :
    F x y * (x*y-y*x) = (x*y-y*x) * F x y := by
  have eq := h.sqL x (y*y)
  rw [h.sqR (x*x), h.sqL, h.sqR] at eq
  apply sub_eq_zero.mp
  calc
    _ = (F x y*x + x*F x y)*y + y*(F x y*x + x*F x y) -
      ((F x y*y + y*F x y)*x + x*(F x y*y + y*F x y)) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr eq

lemma commute_bracket (h : DefectLaws F) (x y : B) :
    F x x * (x*y-y*x) = (x*y-y*x) * F x x := by
  have e := h.commute_cross x (x+y)
  rw [show x*(x+y)-(x+y)*x = x*y-y*x by noncomm_ring, h.addR, add_mul, mul_add,
    h.commute_cross x y] at e
  exact add_right_cancel e

lemma commute_self (h : DefectLaws F) (ss : JSemisimple B) (x : B) :
    F x x*x = x*F x x := by
  let q := F x x
  let c := q*x - x*q
  have ann (y : B) : (x*y-y*x)*c = 0 := by
    have e := h.commute_bracket x (y*x)
    rw [show x*(y*x)-y*x*x = (x*y-y*x)*x by noncomm_ring, ← mul_assoc,
        h.commute_bracket x y, mul_assoc (x*y-y*x), mul_assoc (x*y-y*x)] at e
    unfold c q
    rw [mul_sub, e, sub_self]
  apply sub_eq_zero.mp
  apply semiprime ss
  intro b
  change c * b * c = 0
  calc
    _ = q * ((x*b-b*x)*c) - (x*(q*b)-q*b*x)*c := by unfold c; noncomm_ring
    _ = 0 := by rw [ann,ann]; noncomm_ring

lemma commute_second (h : DefectLaws F) (ss : JSemisimple B) (x y : B) :
    F x x * (F x x*y-y*F x x) = (F x x*y-y*F x x) * F x x := by
  have hp := h.commute_self ss (x+y)
  have hm := h.commute_self ss (x + -y)
  have l (b : B) : F (-y) b = -F y b := by
    have hz : F 0 b = 0 := by
      have hh := h.addL 0 0 b
      rw [zero_add] at hh
      exact add_left_cancel (show F 0 b + F 0 b = F 0 b + 0 by rw [← hh,add_zero])
    exact eq_neg_of_add_eq_zero_left (by rw [← h.addL,neg_add_cancel,hz])
  have r (b : B) : F b (-y) = -F b y := by
    have hz : F b 0 = 0 := by
      have hh := h.addR b 0 0
      rw [zero_add] at hh
      exact add_left_cancel (show F b 0 + F b 0 = F b 0 + 0 by rw [← hh,add_zero])
    exact eq_neg_of_add_eq_zero_left (by rw [← h.addR,neg_add_cancel,hz])
  simp only [h.addL,h.addR,l,r,neg_neg] at hp hm
  let D := F x x*y-y*F x x - (x*(F x y+F y x)-(F x y+F y x)*x)
  have hd : D = 0 := by
    apply double_cancel
    let P := F x x+F x y+(F y x+F y y)
    let M := F x x + -F x y + (-F y x+F y y)
    calc
      _ = (P*(x+y)-(x+y)*P) - (M*(x + -y)-(x + -y)*M)
         - ((F y y*y-y*F y y)+(F y y*y-y*F y y)) := by unfold D P M; noncomm_ring
      _ = 0+0 := by
        change P*(x+y) = (x+y)*P at hp
        change M*(x + -y) = (x + -y)*M at hm
        rw [hp,hm,h.commute_self ss y]; abel
  rw [sub_eq_zero.mp hd]
  exact h.commute_bracket x _


/-- Associativity forces the diagonal error to be square-zero. -/
lemma square_zero (h : DefectLaws F) (ss : JSemisimple B) (x : B) :
    F x x * F x x = 0 := by
  let q := F x x
  have ec : q*x=x*q := h.commute_self ss x
  have e1 := h.assoc x x x
  rw [h.addL,h.addR,h.sqL,h.sqR,add_mul,mul_add,mul_assoc x x x, h.commute_self ss x] at e1
  have sym : F q x = F x q := add_left_cancel (add_left_cancel e1)
  have e := h.assoc (x*x) x x
  rw [h.addL (x*x*x),h.addR (x*x) (x*x),h.cube,h.sqR (x*x),h.sqL x (F x x),
    h.sqL x x,h.polar (F x x) x x, sym] at e
  apply double_cancel
  have e' := sub_eq_zero.mpr e
  change F x x*x = x*F x x at ec
  rw [← sub_zero (0+0), ← e']
  noncomm_ring [ec]

/-- No derivation theorem or continuity of the second multiplication is required. -/
theorem diagonal (h : DefectLaws F) (ss : JSemisimple B) (x : B) : F x x = 0 := by
  apply semiprime ss
  intro b
  have e := h.commute_second ss x b
  rw [mul_sub, sub_mul, ← mul_assoc (F x x) (F x x), mul_assoc b (F x x) (F x x),
      h.square_zero ss, zero_mul, mul_zero, sub_zero, zero_sub, ← mul_assoc] at e
  apply double_cancel
  rw [zero_add]
  exact neg_eq_iff_add_eq_zero.mp e
end DefectLaws
end Kaplansky

/-! ## Kaplansky -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T : A →ₗ[ℂ] B}

/-- The paper only needs the self-map case of Theorem 1.1. -/
theorem unital_reduction (H : Theorem11 B B) (h : Input T) : Jordan T := by
  obtain ⟨S,hs⟩ := h.section_exists
  have E (u v : B) : u*v + defect T S u v = T (S u * S v) := by
    unfold defect; abel
  have laws : DefectLaws (defect T S) := by
    refine ⟨?_, ?_, defect_left H h hs, defect_right H h hs, ?_⟩
    · intro u v w
      simp only [defect, map_add,add_mul]; abel
    · intro u v w
      simp only [defect, map_add,mul_add]; abel
    · intro x y z
      rw [E, E, E, E]
      calc
        _ = T ((S x * S y) * S z) := h.congr_mul (hs _) rfl
        _ = T (S x * (S y * S z)) := by rw [mul_assoc]
        _ = _ := h.congr_mul rfl (hs _).symm
  intro x
  have e := laws.diagonal h.ss (T x)
  exact (h.congr_mul (hs (T x)).symm (hs (T x)).symm).trans (sub_eq_zero.mp e)

/-- Formal conditional form of the Jordan assertion of Proposition 5.2. -/
theorem proposition52_of_theorem11 (H : Theorem11 B B) (ss : Ring.jacobson B = ⊥)
    (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hi : ∀ a, spectrum ℂ (T a) ⊆ spectrum ℂ a) :
    ∀ x, T (x ^ 2) = T x ^ 2 := by
  have hu : PreservesUnits T := fun a ha =>
    (spectrum.zero_notMem_iff ℂ).mp (fun h => (spectrum.zero_notMem_iff ℂ).mpr ha (hi a h))
  simpa only [pow_two] using (show ∀ x, T (x*x) = T x * T x from
    unital_reduction H ⟨ss,hs,h1,hu⟩)

def normalize (T : A →ₗ[ℂ] B) : A →ₗ[ℂ] B :=
  (LinearMap.mulLeft ℂ (Ring.inverse (T 1))).comp T

theorem normalized_input (ss : JSemisimple B) (hs : Function.Surjective T)
    (hu : PreservesUnits T) : Input (normalize T) := by
  have ht := hu 1 isUnit_one
  refine ⟨ss, ?_, Ring.inverse_mul_cancel _ ht, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hs (T 1*y)
    refine ⟨x,?_⟩
    change Ring.inverse (T 1) * T x = y
    rw [hx,← mul_assoc,Ring.inverse_mul_cancel _ ht, one_mul]
  · intro x hx
    exact (inv_unit ht).mul (hu x hx)

lemma recover (hu : PreservesUnits T) (x : A) : T 1 * normalize T x = T x := by
  change T 1 * (Ring.inverse (T 1) * T x) = T x
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (hu 1 isUnit_one),one_mul]

/-- UNCONDITIONAL. No spectral-isometry hypothesis. The kernel is a closed
two-sided ideal containing the Jacobson radical of the source. -/
theorem automatic_and_kernel (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    IsUnit (T 1) ∧ Continuous T ∧ IsClosed {k : A | T k = 0} ∧
    (∀ a k : A, T k = 0 → T (a * k) = 0 ∧ T (k * a) = 0) ∧
    (∀ a ∈ Ring.jacobson A, T a = 0) := by
  have h := normalized_input ss hs hu
  have eq : (fun x => T 1 * normalize T x) = T := funext (recover hu)
  have hc : Continuous T := eq ▸ (continuous_const.mul h.cont : Continuous
    (fun x => T 1 * normalize T x))
  refine ⟨hu 1 isUnit_one,hc,isClosed_eq hc continuous_const,?_,?_⟩
  · intro a k hk
    have hz : normalize T k = 0 := by
      change Ring.inverse (T 1) * T k = 0
      rw [hk,mul_zero]
    obtain ⟨l,r⟩ := h.ideal hz a
    rw [← recover hu (a*k),← recover hu (k*a),l,r,mul_zero]
    exact ⟨rfl,rfl⟩
  · intro a ha
    have e := kills_radical ss h.onto (rad_map h.unit h.pres) ha
    rw [← recover hu a, e, mul_zero]

/-- The non-unital Jordan assertion, conditional on Theorem 1.1 for B → B. -/
theorem weighted_of_theorem11 (H : Theorem11 B B) (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    ∀ x, T (x ^ 2) = T x * Ring.inverse (T 1) * T x := by
  have h := normalized_input ss hs hu
  have hj := unital_reduction H h
  intro x
  rw [pow_two, ← recover hu (x*x), hj x, ← mul_assoc, recover hu x, mul_assoc]
  rfl

/-- The unital Kaplansky implication, conditional ONLY on the self-map
spectral isometry theorem. -/
theorem kaplansky_of_theorem11 (H : Theorem11 B B) (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    ∀ x, T (x ^ 2) = T x ^ 2 := by
  intro x
  simpa [h1,pow_two] using weighted_of_theorem11 H T ss hs hu x

end Kaplansky

/-! ## Comm -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedCommRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

open NormedSpace

theorem multiplicative_comm (T : A →ₗ[ℂ] B) (ss : Ring.jacobson B = ⊥)
    (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) (a x : A) : T (a * x) = T a * T x := by
  have h : Input T := ⟨ss, hs, h1, hu⟩
  let f : ℂ → B := fun z => leftTwist T a z x
  have d : Differentiable ℂ f :=
    (h.inv_diff a).mul (h.diff.comp ((differentiable_exp_smul_const ℂ a).mul
      (differentiable_const x)))
  have zero : ∀ φ : WeakDual.characterSpace ℂ B, φ (T (a * x) - T a * T x) = 0 := by
    intro φ
    let ψ : B →L[ℂ] ℂ := φ.val
    have bd : Bornology.IsBounded (range (ψ ∘ f)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨rad (T x), ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [← h.left_rad a x z]
      exact le_rad (AlgHom.apply_mem_spectrum φ (f z))
    have c := (ψ.differentiable.comp d).apply_eq_apply_of_bounded bd
    have eq : ψ ∘ f = fun _ => ψ (f 0) := funext (fun z => c z 0)
    have de : HasDerivAt (ψ ∘ f) (ψ (T (a * x) - T a * T x)) 0 :=
      ψ.hasFDerivAt.comp_hasDerivAt 0 (h.left_deriv a x)
    rw [eq] at de
    exact de.unique (hasDerivAt_const _ _)
  apply sub_eq_zero.mp
  apply js_zero ss
  apply belongs
  intro b
  by_contra hn
  obtain ⟨φ,hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hn
  rw [map_sub, map_one, map_mul, zero φ, mul_zero, sub_zero] at hφ
  exact one_ne_zero hφ

end Kaplansky

/-! ## Gauge -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- Express an upper bound on the auxiliary spectral gauge without a supremum. -/
def GaugeBound (y : A) (L : ℝ) : Prop := ∀ c : A, ‖c‖ ≤ 1 → rad (y*c) ≤ L

lemma GaugeBound.scale {y : A} {L : ℝ} (h : GaugeBound y L) (c : A) :
    rad (y*c) ≤ L * ‖c‖ := by
  by_cases hc : c = 0
  · rw [hc, mul_zero, norm_zero, mul_zero]
    simpa using rad_le_norm (0 : A)
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hn : ‖((‖c‖ : ℂ)⁻¹)‖ = ‖c‖⁻¹ := by rw [norm_inv, Complex.norm_real,Real.norm_of_nonneg hc'.le]
  have H := h (((‖c‖ : ℂ)⁻¹) • c) (by rw [norm_smul,hn,inv_mul_cancel₀ hc'.ne'])
  rw [mul_smul_comm, rad_smul, hn, inv_mul_le_iff₀ hc',mul_comm ‖c‖] at H
  exact H

theorem gauge_zero (ss : JSemisimple A) {y : A} (h : GaugeBound y 0) : y = 0 := by
  apply js_zero ss
  apply belongs
  intro b
  have ht := h.scale b
  rw [zero_mul] at ht
  have hnot : (1:ℂ) ∉ spectrum ℂ (b*y) := by
    intro hm
    have H : (1:ℂ) ∈ spectrum ℂ (y*b) :=
      (spectrum.unit_mem_mul_comm (r := (1:ℂˣ))).mp hm
    have : ‖(1:ℂ)‖ ≤ 0 := (le_rad H).trans ht
    norm_num at this
  simpa using spectrum.notMem_iff.mp hnot

/-- The perturbation bound in Lemma 2.1. No triangle inequality for the
spectral radius is used. -/
theorem GaugeBound.add {y : A} {L : ℝ} (h : GaugeBound y L) (hL : 0 ≤ L) (u : A) :
    GaugeBound (y + u) (L + ‖u‖) := by
  intro c hc
  obtain ⟨z,hz,eq⟩ := attain ((y+u)*c)
  by_contra! hbig
  rw [← eq] at hbig
  have hu : ‖u*c‖ ≤ ‖u‖ := (norm_mul_le u c).trans (mul_le_of_le_one_right (norm_nonneg _) hc)
  let a := algebraMap ℂ A z - u*c
  have ha : IsUnit a := spectrum.notMem_iff.mp (fun hm =>
    (spectrum.norm_le_norm_of_mem hm).not_gt (by linarith))
  let e := Ring.inverse a
  have he : a*e = 1 := Ring.mul_inverse_cancel _ ha
  have ep : 0 < ‖e‖ := norm_pos_iff.mpr (inv_unit ha).ne_zero
  have hz' : z • e = 1 + u*c*e := by
    unfold a at he
    rw [sub_mul, ← Algebra.smul_def] at he
    exact sub_eq_iff_eq_add.mp he
  have hn : ‖z‖ * ‖e‖ ≤ 1 + ‖u‖ * ‖e‖ := by
    rw [← norm_smul, hz']
    apply (norm_add_le _ _).trans
    rw [norm_one]
    exact add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu ep.le))
  have hl : L * ‖e‖ < 1 := by nlinarith [mul_lt_mul_of_pos_right hbig ep]
  have hce : ‖c*e‖ ≤ ‖e‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left ep.le hc)
  have hv := norm_small_unit ((h.scale (c*e)).trans_lt
    ((mul_le_mul_of_nonneg_left hce hL).trans_lt hl))
  have H := hv.mul ha
  rw [sub_mul,one_mul,mul_assoc,mul_assoc,show e*a = 1 from Ring.inverse_mul_cancel _ ha,
    mul_one] at H
  apply spectrum.mem_iff.mp hz
  rw [add_mul, add_comm, ← sub_sub]
  exact H

end Kaplansky

/-! ## Disk -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- A circle invariant under inversion. Its real intercepts are 1/2 and 2. -/
def ctr : ℂ := ((5/4 : ℝ) : ℂ)

theorem inv_disk {z : ℂ} (h : ‖z - ctr‖ < 3/4) : ‖z⁻¹ - ctr‖ < 3/4 := by
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num [ctr] at h
  have e : z⁻¹ - ctr = (1 - ctr*z) / z := by field_simp
  rw [e, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hn)]
  have he : ‖1-ctr*z‖^2 - (3/4*‖z‖)^2 = ‖z-ctr‖^2 - (3/4)^2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [ctr, Complex.normSq_apply, Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  nlinarith [norm_nonneg (z-ctr), norm_nonneg z]

def InDisk (x : A) : Prop := ∀ z ∈ spectrum ℂ x, ‖z - ctr‖ < 3/4

lemma inDisk_iff (x : A) :
    InDisk x ↔ rad (x - algebraMap ℂ A ctr) < 3/4 := by
  have hs (z : ℂ) : z + ctr ∈ spectrum ℂ x ↔ z ∈ spectrum ℂ (x - algebraMap ℂ A ctr) := by
    rw [spectrum.add_mem_iff,sub_eq_neg_add]
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := attain (x - algebraMap ℂ A ctr)
    simpa only [add_sub_cancel_right,e] using h _ ((hs z).mpr hz)
  · intro h z hz
    exact (le_rad ((hs (z-ctr)).mp (by rwa [sub_add_cancel]))).trans_lt h

lemma InDisk.unit {x : A} (h : InDisk x) : IsUnit x := by
  rw [← spectrum.zero_notMem_iff ℂ]
  intro hz
  have he := h 0 hz
  norm_num [ctr] at he

lemma InDisk.inv {x : A} (h : InDisk x) : InDisk (Ring.inverse x) := by
  obtain ⟨u,rfl⟩ := h.unit
  rw [Ring.inverse_unit]
  intro z hz
  have h' := inv_disk (h z⁻¹ (spectrum.inv₀_mem_iff.mpr hz))
  rwa [inv_inv] at h'

lemma InDisk.map {x : A} (h : InDisk x) (T : A ≃L[ℂ] B) (h1 : T 1 = 1)
    (hi : ∀ a, rad (T a) = rad a) : InDisk (T x) := by
  have he : T (algebraMap ℂ A ctr) = algebraMap ℂ B ctr := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul,h1,Algebra.algebraMap_eq_smul_one]
  rw [inDisk_iff, ← he, ← map_sub,hi, ← inDisk_iff]
  exact h

lemma disk_start (x : A) (hx : ‖x‖ < 1/2) : InDisk (1+x) := by
  have h : ‖1 - algebraMap ℂ A ctr‖ = 1/4 := by
    rw [← map_one (algebraMap ℂ A), ← map_sub, Algebra.algebraMap_eq_smul_one,
      norm_smul, norm_one,mul_one]
    rw [show (1:ℂ)-ctr = ((-1/4:ℝ):ℂ) by unfold ctr; push_cast; ring]
    norm_num
  rw [inDisk_iff,add_sub_right_comm]
  exact (rad_le_norm _).trans_lt ((norm_add_le _ _).trans_lt (by linarith))

end Kaplansky

/-! ## Jets -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- An exact quadratic expansion with differentiable coefficient function
on the entire test disk. Records spectral control for the next inversion. -/
def DiskJet (s : ℝ) (f : ℂ → A) (p q : A) : Prop :=
  (∀ z ∈ closedBall (0:ℂ) s, InDisk (f z)) ∧
  ∃ g : ℂ → A, DifferentiableOn ℂ g (closedBall 0 s) ∧ g 0 = q ∧
    ∀ z ∈ closedBall (0:ℂ) s, f z = 1 + z • p + z^2 • g z

lemma DiskJet.start (s : ℝ) (p : A) (hs : s*‖p‖ < 1/2) :
    DiskJet s (fun z : ℂ => 1 + z • p) p 0 := by
  refine ⟨?_,fun _ => 0,differentiableOn_const _,rfl,by simp⟩
  intro z hz
  apply disk_start
  rw [mem_closedBall,dist_zero_right] at hz
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt hs

variable {s : ℝ} {f : ℂ → A} {p q : A}

lemma DiskJet.map (h : DiskJet s f p q) (T : A ≃L[ℂ] B) (h1 : T 1 = 1)
    (hi : ∀ a, rad (T a) = rad a) : DiskJet s (fun z => T (f z)) (T p) (T q) := by
  obtain ⟨hd,g,hg,h0,e⟩ := h
  refine ⟨fun z hz => (hd z hz).map T h1 hi,fun z => T (g z),?_,congrArg T h0,?_⟩
  · intro z hz
    exact (T.differentiable (g z)).comp_differentiableWithinAt z (hg z hz)
  · intro z hz
    dsimp only
    rw [e z hz, map_add,map_add,h1,map_smul,map_smul]

lemma inv_expansion (z : ℂ) (p g i : A) (h : (1 + z • (p+z • g))*i = 1) :
    i = 1 + z • (-p) + z^2 • ((p+z • g)*(p+z • g)*i - g) := by
  let d := p + z • g
  have hh : i + z • (d*i) = 1 := by rw [add_mul, one_mul,smul_mul_assoc] at h; exact h
  have h2 := congrArg (fun x => z • (d*x)) hh
  change z • (d * (i + z • (d*i))) = z • (d*1) at h2
  rw [mul_add,mul_one,mul_smul_comm,smul_add,smul_smul,← mul_assoc,← pow_two] at h2
  change i = 1 + z • (-p) + z^2 • (d*d*i - g)
  rw [smul_neg,smul_sub]
  have e : z • d = z • p + z^2 • g := by unfold d; rw [smul_add,smul_smul,pow_two]
  rw [e] at h2
  calc
    i = 1 - z • (d*i) := eq_sub_of_add_eq hh
    _ = _ := by rw [eq_sub_of_add_eq h2]; abel

lemma DiskJet.inv (h : DiskJet s f p q) :
    DiskJet s (fun z => Ring.inverse (f z)) (-p) (p*p-q) := by
  obtain ⟨hd,g,hg,h0,e⟩ := h
  let d : ℂ → A := fun z => p + z • g z
  let t : ℂ → A := fun z => 1 + z • d z
  let i : ℂ → A := fun z => Ring.inverse (t z)
  have he (z) (hz : z ∈ closedBall (0:ℂ) s) : f z = t z := by
    rw [e z hz]
    simp only [t,d,smul_add,smul_smul, pow_two,add_assoc]
  have hu (z) (hz : z ∈ closedBall (0:ℂ) s) : IsUnit (t z) := he z hz ▸ (hd z hz).unit
  have dd : DifferentiableOn ℂ d (closedBall 0 s) :=
    (differentiableOn_const p).add (differentiableOn_id.smul hg)
  have dt : DifferentiableOn ℂ t (closedBall 0 s) :=
    (differentiableOn_const _).add (differentiableOn_id.smul dd)
  have di : DifferentiableOn ℂ i (closedBall 0 s) := fun z hz =>
    (differentiableAt_inverse (𝕜 := ℂ) (hu z hz)).comp_differentiableWithinAt z (dt z hz)
  refine ⟨fun z hz => (hd z hz).inv,fun z => d z*d z*i z - g z,
    ((dd.mul dd).mul di).sub hg, by simp [d,i,t,h0],?_⟩
  intro z hz
  dsimp only
  rw [he z hz]
  exact inv_expansion z p (g z) (i z) (Ring.mul_inverse_cancel _ (hu z hz))

end Kaplansky

/-! ## Iterate -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- First invert in the transported product, then in the original product. -/
def doubleInv (T : A ≃L[ℂ] B) (x : B) : B :=
  Ring.inverse (T (Ring.inverse (T.symm x)))

def secondCoeff (T : A ≃L[ℂ] B) (p : B) : B :=
  p*p - T (T.symm p * T.symm p)

theorem iterated_jet (T : A ≃L[ℂ] B) (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (s : ℝ) (p : B) (hs : s*‖p‖ < 1/2) (n : ℕ) :
    DiskJet s (fun z : ℂ => (doubleInv T)^[n] (1 + z • p)) p (n • secondCoeff T p) := by
  induction n with
  | zero => simpa using DiskJet.start s p hs
  | succ n ih =>
    have u : T.symm 1 = 1 := T.symm_apply_eq.mpr h1.symm
    have r : ∀ x, rad (T.symm x) = rad x := fun x => by rw [← hi (T.symm x),T.apply_symm_apply]
    have j := (((ih.map T.symm u r).inv).map T h1 hi).inv
    simp only [map_neg,neg_neg,T.apply_symm_apply,neg_mul_neg,map_sub,map_nsmul] at j
    rw [succ_nsmul]
    have e : n • secondCoeff T p + secondCoeff T p =
        p*p - (T (T.symm p*T.symm p) - n • secondCoeff T p) := by
      unfold secondCoeff; abel
    rw [e]
    simp only [Function.iterate_succ_apply']
    exact j

lemma rad_nsmul (n : ℕ) (x : B) : rad (n • x) = n * rad x := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, rad_smul,Complex.norm_natCast]

/-- A bound on the boundary of the disk controls the second coefficient.
The loss from removing the linear term is explicit. -/
theorem coeff_bound {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    {f : ℂ → B} {p q : B} (h : DiskJet s f p q)
    (hbd : ∀ z : ℂ, ‖z‖ = s → GaugeBound (f z - 1) L) :
    GaugeBound q ((L + s*‖p‖) / s^2) := by
  obtain ⟨_,g,hg,h0,e⟩ := h
  intro c hc
  rw [← h0]
  refine rad_max (f := fun z => g z*c) (isCompact_closedBall (0:ℂ) s)
    (hg.mul (differentiableOn_const c)) (by positivity) ?_ (mem_closedBall_self hs.le)
  intro z hz
  have ez := e z (isClosed_closedBall.frontier_subset hz)
  rw [frontier_closedBall _ hs.ne',mem_sphere,dist_zero_right] at hz
  have h' := (hbd z hz).add hL (-(z • p)) c hc
  rw [show f z - 1 + -(z • p) = z^2 • g z by rw [ez]; abel,
      smul_mul_assoc,rad_smul,norm_pow,norm_neg,norm_smul,hz] at h'
  rw [le_div_iff₀ (sq_pos_of_pos hs),mul_comm]
  exact h'

end Kaplansky

/-! ## Growth -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- Rescaled iterate P_n. The arguments below use only n > 0. -/
def rescaled (T : A ≃L[ℂ] B) (n : ℕ) (w : B) : B :=
  n • ((doubleInv T)^[n] (1 + (n:ℂ)⁻¹ • w) - 1)

/-- The upper estimate of (4.1), with a fixed slack of one. The order of
quantifiers allows M to depend on η but requires it to be independent of R.
This follows below from the orbit estimates. -/
def Growth (T : A ≃L[ℂ] B) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ w : B, ‖w‖ ≤ R →
      GaugeBound (rescaled T n w) (R+M+(R+M)^2/η+1)

lemma rescaled_bound (T : A ≃L[ℂ] B) (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (p : B) {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    {n : ℕ} (hn : 2*(s*‖p‖) < (n : ℝ))
    (hbd : ∀ w : B, ‖w‖ ≤ s*‖p‖ → GaugeBound (rescaled T n w) L) :
    GaugeBound (secondCoeff T p) ((L + s*‖p‖) / s^2) := by
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn'' : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have r : s/n*‖p‖ < 1/2 := by rw [div_mul_eq_mul_div,div_lt_iff₀ hn']; linarith
  have hb (z : ℂ) (hz : ‖z‖ = s / n) :
      GaugeBound ((doubleInv T)^[n] (1 + z • p) - 1) (L/n) := by
    have hw : ‖(n:ℂ) • z • p‖ ≤ s*‖p‖ := by
      rw [norm_smul,norm_smul,Complex.norm_natCast,hz]
      exact le_of_eq (by field_simp)
    intro c hc
    have hh := hbd _ hw c hc
    rw [rescaled,inv_smul_smul₀ hn'',smul_mul_assoc,rad_nsmul] at hh
    rwa [le_div_iff₀ hn',mul_comm]
  have h := coeff_bound (div_pos hs hn') (div_nonneg hL hn'.le)
    (iterated_jet T h1 hi _ p r n) hb
  intro c hc
  have hc' := h c hc
  rw [smul_mul_assoc,rad_nsmul] at hc'
  have e : (L/n + s/n*‖p‖) / (s/n)^2 = n*((L + s*‖p‖)/s^2) := by
    field_simp
  rw [e] at hc'
  exact le_of_mul_le_mul_left hc' hn'

theorem growth_coeff (T : A ≃L[ℂ] B) (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (hg : Growth T) (p : B) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 < s → GaugeBound (secondCoeff T p)
      ((s*‖p‖+M+(s*‖p‖+M)^2/η+1 + s*‖p‖) / s^2) := by
  obtain ⟨M,hm,h⟩ := hg η hη
  refine ⟨M,hm,fun s hs => ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 2*(s*‖p‖) < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,hn,hb⟩ := (hlarge.and (h (s*‖p‖) (by positivity))).exists
  exact rescaled_bound T h1 hi p hs (by positivity) hn hb

end Kaplansky

/-! ## Endpoint -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- The two large-parameter choices in the last step. -/
lemma two_parameters {x t : ℝ} (hx : 0 ≤ x)
    (h : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 < s →
      t ≤ (s*x+M+(s*x+M)^2/η+1+s*x)/s^2) : t ≤ 0 := by
  by_contra! ht
  obtain ⟨η,hη⟩ := exists_gt (2*(x+1)^2/t)
  have he : 0 < η := lt_trans (by positivity) hη
  obtain ⟨M,hm,hM⟩ := h η he
  obtain ⟨s,hs⟩ := exists_gt (max (M+1) (4*(x+1)/t))
  have hs₁ := (max_lt_iff.mp hs).1
  have hs₂ := (div_lt_iff₀ ht).mp (max_lt_iff.mp hs).2
  have hp : 0 < s := by linarith
  have h1 : s*x+M+1+s*x < t*s^2/2 := by
    nlinarith [mul_lt_mul_of_pos_right hs₂ hp]
  have h2 : (s*x+M)^2/η < t*s^2/2 := by
    rw [div_lt_iff₀ he]
    have h3 : (s*x+M)^2 ≤ (s*(x+1))^2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    apply h3.trans_lt
    rw [mul_pow]
    nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ ht).mp hη) (sq_pos_of_pos hp)]
  have h4 := (le_div_iff₀ (sq_pos_of_pos hp)).mp (hM s hp)
  linarith

theorem squares_of_growth (ss : JSemisimple B) (T : A ≃L[ℂ] B) (h1 : T 1 = 1)
    (hi : ∀ a, rad (T a) = rad a) (hg : Growth T) (x : A) :
    T (x*x) = T x * T x := by
  have hz : secondCoeff T (T x) = 0 := by
    apply gauge_zero ss
    intro c hc
    apply two_parameters (norm_nonneg (T x))
    intro η hη
    obtain ⟨M,hm,hM⟩ := growth_coeff T h1 hi hg (T x) hη
    exact ⟨M,hm,fun s hs => hM s hs c hc⟩
  rw [secondCoeff,T.symm_apply_apply,sub_eq_zero] at hz
  exact hz.symm

/-- Growth estimate for unital spectral isometries, written using
continuous linear equivalences because both directions are continuous. -/
def GrowthEstimate (A B : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] : Prop :=
  JSemisimple A → JSemisimple B → ∀ T : A ≃L[ℂ] B, T 1 = 1 →
    (∀ a, spectralRadius ℂ (T a) = spectralRadius ℂ a) → Growth T

theorem theorem11_of_growth (G : GrowthEstimate A B) : Theorem11 A B := by
  intro sa sb T h1 hs hi
  have inj := isometry_injective sa T hi
  have hr (a : A) : rad (T a) = rad a := congrArg ENNReal.toReal (hi a)
  have hc := automatic_continuity sb hs (fun a => (hr a).le)
  let E := LinearEquiv.ofBijective T ⟨inj,hs⟩
  let U : A ≃L[ℂ] B := E.toContinuousLinearEquivOfContinuous hc
  exact ⟨⟨inj,hs⟩,squares_of_growth sb U h1 hr (G sa sb U h1 hi)⟩

/-- Conditional only on the stated uniform estimate for self-maps of B.
Neither multiplicativity nor any square identity occurs in the estimate. -/
theorem kaplansky_of_growth (G : GrowthEstimate B B) (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) : ∀ x, T (x ^ 2) = T x ^ 2 :=
  kaplansky_of_theorem11 (theorem11_of_growth G) T ss hs h1 hu

end Kaplansky

/-! ## Resolvent -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

lemma GaugeBound.smul {y : A} {L : ℝ} (h : GaugeBound y L) (z : ℂ) :
    GaugeBound (z • y) (‖z‖ * L) := by
  intro c hc
  rw [smul_mul_assoc,rad_smul]
  exact mul_le_mul_of_nonneg_left (h c hc) (norm_nonneg z)

lemma inverse_gauge {a : A} {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ v : A, ‖v‖ < δ → IsUnit (a-v)) :
    GaugeBound (Ring.inverse a) (1/δ) := by
  have ha : IsUnit a := by simpa using hu 0 (by simpa)
  intro c hc
  obtain ⟨z,hz,eq⟩ := attain (Ring.inverse a*c)
  by_contra! h
  rw [← eq,div_lt_iff₀ hδ] at h
  have hp : 0 < ‖z‖ := by by_contra! he; nlinarith
  have hn := norm_pos_iff.mp hp
  have hh : ‖z⁻¹ • c‖ < δ := by
    rw [norm_smul,norm_inv,inv_mul_lt_iff₀ hp]; linarith
  have H := ((inv_unit ha).mul (hu _ hh))
  rw [mul_sub,Ring.inverse_mul_cancel _ ha,mul_smul_comm] at H
  have H' := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ A)).mul H
  rw [mul_sub,mul_one,← Algebra.smul_def,smul_inv_smul₀ hn] at H'
  exact spectrum.mem_iff.mp hz H'

/-- Equation (2.2), using only invertibility under perturbations on the boundary. -/
theorem resolvent_gauge {y : A} {L δ : ℝ} (hδ : 0 < δ) (hy : rad y < L)
    (hu : ∀ ζ : ℂ, ‖ζ‖ = L → ∀ v : A, ‖v‖ < δ → IsUnit (algebraMap ℂ A ζ - y - v)) :
    GaugeBound y (L+L^2/δ) := by
  have hL := lt_of_le_of_lt (rad_nonneg y) hy
  let s := closedBall (0:ℂ) L⁻¹
  let a := fun z : ℂ => 1 - z • y
  let i := fun z : ℂ => Ring.inverse (a z)
  have ua (z) (hz : z ∈ s) : IsUnit (a z) := by
    apply norm_small_unit
    rw [rad_smul]
    have hn := mem_closedBall.mp hz
    rw [dist_zero_right] at hn
    apply (mul_le_mul_of_nonneg_right hn (rad_nonneg _)).trans_lt
    rwa [inv_mul_lt_iff₀ hL, mul_one]
  have da : Differentiable ℂ a :=
    (differentiable_const _).sub (differentiable_id.fun_smul (differentiable_const y))
  have di : DifferentiableOn ℂ i s := fun z hz =>
    (differentiableAt_inverse (𝕜 := ℂ) (ua z hz)).comp_differentiableWithinAt z
      (da.differentiableOn z hz)
  intro c hc
  have h0 : i 0 = 1 := by simp [i,a]
  have he : i 0 * y * c = y * c := by rw [h0,one_mul]
  rw [← he]
  refine rad_max (f := fun z => i z * y * c) (isCompact_closedBall _ _)
    ((di.mul (differentiableOn_const _)).mul (differentiableOn_const _)) (by positivity)
    ?_ (mem_closedBall_self (inv_nonneg.mpr hL.le))
  intro z hz
  have hzs := isClosed_closedBall.frontier_subset hz
  rw [frontier_closedBall _ (inv_ne_zero hL.ne'),mem_sphere,dist_zero_right] at hz
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ inv_pos.mpr hL)
  have hez : ‖z⁻¹‖ = L := by rw [norm_inv,hz,inv_inv]
  let b := algebraMap ℂ A z⁻¹ - y
  have hb : IsUnit b := by simpa [b] using hu z⁻¹ hez 0 (by simpa)
  have bi : b = z⁻¹ • a z := by
    dsimp [b,a]
    rw [smul_sub,inv_smul_smul₀ hn,Algebra.algebraMap_eq_smul_one]
  have ui : i z = z⁻¹ • Ring.inverse b := by
    calc
      _ = Ring.inverse b * (b * i z) := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hb,one_mul]
      _ = _ := by
        have h : b * i z = z⁻¹ • (1:A) := by rw [bi,smul_mul_assoc,Ring.mul_inverse_cancel _ (ua z hzs)]
        rw [h,mul_smul_comm,mul_one]
  have iy : i z * y = z⁻¹ • (i z + -1) := by
    have e : i z - z • (i z * y) = 1 := by
      simpa only [a,mul_sub,mul_one,mul_smul_comm] using Ring.inverse_mul_cancel _ (ua z hzs)
    have ee : i z + -1 = z • (i z*y) := by
      rw [← sub_eq_add_neg]; apply sub_eq_iff_eq_add.mpr; rw [add_comm]; exact sub_eq_iff_eq_add.mp e
    rw [ee,inv_smul_smul₀ hn]
  have g : GaugeBound (i z) (L*(1/δ)) := by
    rw [ui,← hez]
    exact (inverse_gauge hδ (hu _ hez)).smul _
  have g' := ((g.add (by positivity) (-1)).smul z⁻¹) c hc
  rw [← iy,hez,norm_neg,norm_one] at g'
  exact g'.trans (le_of_eq (by ring))

end Kaplansky

/-! ## Relative -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- Backward iteration undoes the two inversions in reverse order. -/
def back (T : A ≃L[ℂ] B) (x : B) : B :=
  T (Ring.inverse (T.symm (Ring.inverse x)))

def orbitBound (T : A ≃L[ℂ] B) (n : ℕ) (b : B) (M : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → (n : ℝ)*‖(back T)^[k] (1 + (n:ℂ)⁻¹ • b) - 1‖ ≤ M

/-- Boundedness on every fixed ball as needed in Section 4, Step 4. -/
def BackwardBounds (T : A ≃L[ℂ] B) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
    ∀ b : B, ‖b‖ ≤ η → orbitBound T n b M

/-- A weaker form of (3.3) sufficient here. The perturbation is in the
original product. The slack 1 is independent of the radius of the two balls. -/
def Comparison (T : A ≃L[ℂ] B) : Prop :=
  ∀ R M : ℝ, 0 ≤ R → 0 ≤ M → ∀ᶠ n : ℕ in atTop,
    ∀ w b : B, ‖w‖ ≤ R → rad b < n → orbitBound T n b M →
    ∀ l : ℂ, ¬IsUnit (l • (1 + (n:ℂ)⁻¹ • b) - (doubleInv T)^[n] (1 + (n:ℂ)⁻¹ • w)) →
      (n:ℝ)*‖l-1‖ < R+M+1

lemma comparison_scaled {T : A ≃L[ℂ] B} (h : Comparison T)
    {R M : ℝ} (hr : 0 ≤ R) (hm : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ w b : B, ‖w‖ ≤ R → rad b < n → orbitBound T n b M →
    ∀ ζ : ℂ, R+M+1 ≤ ‖ζ‖ →
    IsUnit (algebraMap ℂ B ζ - rescaled T n w + (1+ζ/n) • b) := by
  filter_upwards [h R M hr hm,eventually_gt_atTop 0] with n hn hn'
  intro w b hw hb ho ζ hζ
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  let X := (doubleInv T)^[n] (1 + (n:ℂ)⁻¹ • w)
  let l := 1+ζ/n
  have hl : IsUnit (l • (1 + (n:ℂ)⁻¹ • b) - X) := by
    by_contra hf
    have H := hn w b hw hb ho l hf
    rw [show l-1 = ζ/n by unfold l; abel,norm_div,Complex.norm_natCast,
      mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast hn'.ne')] at H
    exact hζ.not_gt H
  have H := ((isUnit_iff_ne_zero.mpr hn0).map (algebraMap ℂ B)).mul hl
  rw [← Algebra.smul_def,smul_sub,smul_add,smul_add,smul_smul (n:ℂ) l,
    smul_smul (n:ℂ) l,smul_smul] at H
  have he : (n:ℂ)*l = n+ζ := by unfold l; field_simp
  have he' : (n:ℂ)*l*(n:ℂ)⁻¹ = l := by field_simp
  rw [he',he,add_smul] at H
  change IsUnit (algebraMap ℂ B ζ - n • (X-1) + l • b)
  rw [Algebra.algebraMap_eq_smul_one, ← Nat.cast_smul_eq_nsmul ℂ,smul_sub]
  convert H using 1
  abel

end Kaplansky

/-! ## StepOne -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- Step 1 with loss in the constants, sufficient for both coefficient arguments. -/
theorem step_one {T : A ≃L[ℂ] B} (h : Comparison T)
    {η M : ℝ} (he : 0 < η) (hm : 0 ≤ M)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ b : B, ‖b‖ ≤ 2*η → orbitBound T n b M)
    {R : ℝ} (hr : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ w : B, ‖w‖ ≤ R →
      GaugeBound (rescaled T n w) (R+M+1+(R+M+1)^2/η) := by
  let L := R+M+1
  have large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [comparison_scaled h hr hm,hb,large (2*η),large (2*L)] with n hc ho hn hn'
  intro w hw
  have hn0 : 0 < (n : ℝ) := by linarith
  have u (b : B) (hbe : ‖b‖ ≤ 2*η) := hc w b hw
    (((rad_le_norm b).trans hbe).trans_lt hn) (ho b hbe)
  have hy : rad (rescaled T n w) < L := by
    obtain ⟨z,hz,eq⟩ := attain (rescaled T n w)
    rw [← eq]
    by_contra! hge
    have H := u 0 (by rw [norm_zero]; positivity) z hge
    rw [smul_zero,add_zero] at H
    exact spectrum.mem_iff.mp hz H
  refine resolvent_gauge he hy ?_
  intro ζ hζ v hv
  let l := 1+ζ/n
  have hl : 1/2 < ‖l‖ := by
    have hs : ‖ζ/n‖ < 1/2 := by rw [norm_div,Complex.norm_natCast,hζ,div_lt_iff₀ hn0]; linarith
    have hle := norm_sub_le l (ζ/n)
    rw [show l-ζ/n = 1 by unfold l; abel,norm_one] at hle
    linarith
  have hpos : 0 < ‖l‖ := by linarith
  have hv' : ‖l⁻¹ • (-v)‖ ≤ 2*η := by
    rw [norm_smul,norm_inv,norm_neg,inv_mul_le_iff₀ hpos]
    nlinarith
  have H := u _ hv' ζ hζ.ge
  change IsUnit (algebraMap ℂ B ζ - rescaled T n w + l • l⁻¹ • (-v)) at H
  rwa [smul_inv_smul₀ (norm_pos_iff.mp hpos),← sub_eq_add_neg] at H

theorem growth_of_comparison {T : A ≃L[ℂ] B} (h : Comparison T) (hb : BackwardBounds T) :
    Growth T := by
  intro η he
  obtain ⟨M,hm,hM⟩ := hb (2*η) (by positivity)
  refine ⟨M+1,by positivity,fun R hr => ?_⟩
  filter_upwards [step_one h he hm hM hr] with n hn
  intro w hw c hc
  apply (hn w hw c hc).trans
  rw [← add_assoc R M]
  exact le_add_of_nonneg_right zero_le_one

/-- Orbit estimates for the indicated pair of algebras. -/
def OrbitEstimates (A B : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] : Prop :=
  JSemisimple A → JSemisimple B → ∀ T : A ≃L[ℂ] B, T 1 = 1 →
    (∀ a, spectralRadius ℂ (T a) = spectralRadius ℂ a) →
    Comparison T ∧ BackwardBounds T

theorem theorem11_of_orbits (H : OrbitEstimates A B) : Theorem11 A B := by
  apply theorem11_of_growth
  intro sa sb T h1 hi
  exact (H sa sb T h1 hi).elim growth_of_comparison

theorem kaplansky_of_orbits (H : OrbitEstimates B B) (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) : ∀ x, T (x ^ 2) = T x ^ 2 :=
  kaplansky_of_theorem11 (theorem11_of_orbits H) T ss hs h1 hu

end Kaplansky

/-! ## Cubic -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- An exact cubic expansion with differentiable coefficient function
on the entire test disk. Records spectral control for the next inversion. -/
def CubicJet (s : ℝ) (f : ℂ → A) (p q r : A) : Prop :=
  (∀ z ∈ closedBall (0:ℂ) s, InDisk (f z)) ∧
  ∃ g : ℂ → A, DifferentiableOn ℂ g (closedBall 0 s) ∧ g 0 = q ∧ HasDerivAt g r 0 ∧
    ∀ z ∈ closedBall (0:ℂ) s, f z = 1 + z • p + z^2 • g z

lemma CubicJet.start (s : ℝ) (p : A) (hs : s*‖p‖ < 1/2) :
    CubicJet s (fun z : ℂ => 1 + z • p) p 0 0 := by
  refine ⟨?_,fun _ => 0,differentiableOn_const _,rfl,hasDerivAt_const _ _,by simp⟩
  intro z hz
  apply disk_start
  rw [mem_closedBall,dist_zero_right] at hz
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt hs

variable {s : ℝ} {f : ℂ → A} {p q r : A}

lemma CubicJet.map (h : CubicJet s f p q r) (T : A ≃L[ℂ] B) (h1 : T 1 = 1)
    (hi : ∀ a, rad (T a) = rad a) : CubicJet s (fun z => T (f z)) (T p) (T q) (T r) := by
  obtain ⟨hd,g,hg,h0,dr,e⟩ := h
  refine ⟨fun z hz => (hd z hz).map T h1 hi,fun z => T (g z),?_,congrArg T h0,T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 dr,?_⟩
  · intro z hz
    exact (T.differentiable (g z)).comp_differentiableWithinAt z (hg z hz)
  · intro z hz
    dsimp only
    rw [e z hz, map_add,map_add,h1,map_smul,map_smul]

lemma CubicJet.inv (h : CubicJet s f p q r) :
    CubicJet s (fun z => Ring.inverse (f z)) (-p) (p*p-q) (q*p+p*q-p*p*p-r) := by
  obtain ⟨hd,g,hg,h0,dr,e⟩ := h
  let d : ℂ → A := fun z => p + z • g z
  let t : ℂ → A := fun z => 1 + z • d z
  let i : ℂ → A := fun z => Ring.inverse (t z)
  have he (z) (hz : z ∈ closedBall (0:ℂ) s) : f z = t z := by
    rw [e z hz]
    simp only [t,d,smul_add,smul_smul, pow_two,add_assoc]
  have hu (z) (hz : z ∈ closedBall (0:ℂ) s) : IsUnit (t z) := he z hz ▸ (hd z hz).unit
  have dd : DifferentiableOn ℂ d (closedBall 0 s) :=
    (differentiableOn_const p).add (differentiableOn_id.smul hg)
  have dt : DifferentiableOn ℂ t (closedBall 0 s) :=
    (differentiableOn_const _).add (differentiableOn_id.smul dd)
  have di : DifferentiableOn ℂ i (closedBall 0 s) := fun z hz =>
    (differentiableAt_inverse (𝕜 := ℂ) (hu z hz)).comp_differentiableWithinAt z (dt z hz)
  have dd0 : HasDerivAt d q 0 := by
    exact ((hasDerivAt_const (0:ℂ) p).add ((hasDerivAt_id' (0:ℂ)).smul dr)).congr_deriv (by simp [h0])
  have dt0 : HasDerivAt t p 0 := by
    exact ((hasDerivAt_const (0:ℂ) (1:A)).add ((hasDerivAt_id' (0:ℂ)).smul dd0)).congr_deriv
      (by simp [d])
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℂ A 1 1)) (t 0) := by
    simpa [t] using hasFDerivAt_ringInverse (𝕜 := ℂ) (1:Aˣ)
  have di0 : HasDerivAt i (-p) 0 := by
    simpa [i,Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using
      hi.comp_hasDerivAt 0 dt0
  have third : HasDerivAt (fun z => d z*d z*i z - g z) (q*p+p*q-p*p*p-r) 0 := by
    exact (((dd0.mul dd0).mul di0).sub dr).congr_deriv (by simp [i,t,d,sub_eq_add_neg])
  refine ⟨fun z hz => (hd z hz).inv,fun z => d z*d z*i z - g z,
    ((dd.mul dd).mul di).sub hg, by simp [d,i,t,h0],third,?_⟩
  intro z hz
  dsimp only
  rw [he z hz]
  exact inv_expansion z p (g z) (i z) (Ring.mul_inverse_cancel _ (hu z hz))

end Kaplansky

/-! ## Third -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

def diffProd (T : A ≃L[ℂ] B) (x y : B) : B := x*y - T (T.symm x*T.symm y)
def cross (T : A ≃L[ℂ] B) (x y : B) : B := diffProd T x y + diffProd T y x
def lead (T : A ≃L[ℂ] B) (p : B) :=
  (2:ℂ)⁻¹ • cross T p (secondCoeff T p)
def thirdTerm (T : A ≃L[ℂ] B) (p : B) :=
  let u := T.symm p
  p*p*p - T (u*u)*p - p*T (u*u) + T (u*u*u)

lemma CubicJet.step {f : ℂ → B} {s : ℝ} {p q r : B} (h : CubicJet s f p q r)
    (T : A ≃L[ℂ] B) (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a) :
    CubicJet s (fun z => doubleInv T (f z)) p (q + secondCoeff T p)
      (r + cross T p q + thirdTerm T p) := by
  have u : T.symm 1 = 1 := T.symm_apply_eq.mpr h1.symm
  have hr : ∀ x, rad (T.symm x) = rad x := fun x => by rw [← hi (T.symm x),T.apply_symm_apply]
  have j := (((h.map T.symm u hr).inv).map T h1 hi).inv
  simp only [map_neg,neg_neg,T.apply_symm_apply,neg_mul_neg,map_sub,map_add,neg_mul,mul_neg,
    mul_sub,sub_mul,sub_neg_eq_add] at j
  convert j using 1
  · rfl
  · unfold secondCoeff; abel
  · simp only [cross,diffProd,thirdTerm]; abel

lemma next_third (n : ℕ) (u v : B) :
    (n+1)^2 • u + (n+1) • (v-u) =
      n^2 • u + n • (v-u) + n • (u+u) + v := by
  rw [show (n+1)^2 = n^2+n+n+1 by ring]
  simp only [add_smul,one_smul,smul_add,smul_sub]; abel

theorem iterated_cubic (T : A ≃L[ℂ] B) (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (s : ℝ) (p : B) (hs : s*‖p‖ < 1/2) (n : ℕ) :
    CubicJet s (fun z : ℂ => (doubleInv T)^[n] (1 + z • p)) p (n • secondCoeff T p)
      (n^2 • lead T p + n • (thirdTerm T p - lead T p)) := by
  induction n with
  | zero => simpa using CubicJet.start s p hs
  | succ n ih =>
    have e : cross T p (n • secondCoeff T p) = n • (lead T p + lead T p) := by
      have hh : lead T p + lead T p = cross T p (secondCoeff T p) := by
        rw [← two_smul ℂ,lead,smul_inv_smul₀ two_ne_zero]
      rw [hh]
      simp only [cross,diffProd,map_nsmul,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub]
    have j := ih.step T h1 hi
    rw [e] at j
    rw [next_third,succ_nsmul]
    simp only [Function.iterate_succ_apply']
    exact j

theorem cubic_bound {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    {f : ℂ → B} {p q r : B} (h : CubicJet s f p q r)
    (hbd : ∀ z : ℂ, ‖z‖ = s → GaugeBound (f z - 1) L) :
    GaugeBound r ((L + s*‖p‖ + s^2*‖q‖) / s^3) := by
  obtain ⟨_,g,hg,h0,dr,e⟩ := h
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0:ℂ) hs)).mpr hg
  intro c hc
  rw [← dr.deriv, ← dslope_same]
  refine rad_max (f := fun z => dslope g 0 z*c) (isCompact_closedBall (0:ℂ) s)
    (hd.mul (differentiableOn_const c)) (by positivity) ?_ (mem_closedBall_self hs.le)
  intro z hz
  have ez := e z (isClosed_closedBall.frontier_subset hz)
  rw [frontier_closedBall _ hs.ne',mem_sphere,dist_zero_right] at hz
  have h' := ((hbd z hz).add hL (-(z • p))).add (by positivity) (-(z^2 • q)) c hc
  have eq : f z - 1 + -(z • p) + -(z^2 • q) = z^3 • dslope g 0 z := by
    have d := sub_smul_dslope g 0 z
    rw [sub_zero,h0] at d
    rw [ez,pow_succ z 2, mul_smul,d,smul_sub]; abel
  rw [eq, smul_mul_assoc,rad_smul,norm_pow,norm_neg,norm_smul,norm_neg,norm_smul,norm_pow,hz] at h'
  rw [le_div_iff₀ (pow_pos hs _),mul_comm]
  exact h'

end Kaplansky

/-! ## CubicLimit -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

lemma norm_nat_smul (n : ℕ) (x : B) : ‖n • x‖ = (n:ℝ) * ‖x‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast]

lemma rescaled_cubic (T : A ≃L[ℂ] B) (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (p : B) {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    {n : ℕ} (hn : 2*(s*‖p‖) < (n : ℝ))
    (hbd : ∀ w : B, ‖w‖ ≤ s*‖p‖ → GaugeBound (rescaled T n w) L) :
    GaugeBound (lead T p) ((L + s*‖p‖ + s^2*‖secondCoeff T p‖) / s^3 +
      ‖thirdTerm T p - lead T p‖ / (n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn'' : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have r : s/n*‖p‖ < 1/2 := by rw [div_mul_eq_mul_div,div_lt_iff₀ hn']; linarith
  have hb (z : ℂ) (hz : ‖z‖ = s / n) :
      GaugeBound ((doubleInv T)^[n] (1 + z • p) - 1) (L/n) := by
    have hw : ‖(n:ℂ) • z • p‖ ≤ s*‖p‖ := by
      rw [norm_smul,norm_smul,Complex.norm_natCast,hz]
      exact le_of_eq (by field_simp)
    intro c hc
    have hh := hbd _ hw c hc
    rw [rescaled,inv_smul_smul₀ hn'',smul_mul_assoc,rad_nsmul] at hh
    rwa [le_div_iff₀ hn',mul_comm]
  have h := cubic_bound (div_pos hs hn') (div_nonneg hL hn'.le)
    (iterated_cubic T h1 hi _ p r n) hb
  intro c hc
  have hh := h.add (by positivity) (-(n • (thirdTerm T p - lead T p))) c hc
  rw [add_neg_cancel_right, smul_mul_assoc,rad_nsmul, Nat.cast_pow, norm_nat_smul, norm_neg,
    norm_nat_smul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  exact hh.trans (le_of_eq (by field_simp))

lemma cubic_scalar {x y M η t : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (hm : 0 ≤ M) (he : 0 < η)
    (h : ∀ s : ℝ, 1 ≤ s → t ≤
      (s*x+M+1+(s*x+M+1)^2/η + s*x + s^2*y)/s^3 + 1/s) : t ≤ 0 := by
  by_contra! ht
  let K := 2*x+M+1+(x+M+1)^2/η+y+1
  obtain ⟨s,hs⟩ := exists_gt (max 1 (K/t))
  obtain ⟨hs1,hk⟩ := max_lt_iff.mp hs
  have hp : 0 < s := by linarith
  have hs2 : s ≤ s^2 := by nlinarith
  have H := h s hs1.le
  have h1 : (s*x+M+1)^2/η ≤ s^2*((x+M+1)^2/η) := by
    rw [← mul_div_assoc,← mul_pow]
    apply div_le_div_of_nonneg_right _ he.le
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have h2 : (s*x+M+1+(s*x+M+1)^2/η + s*x + s^2*y)/s^3 + 1/s ≤ K/s := by
    rw [show 1/s = s^2/s^3 by field_simp, ← add_div,div_le_div_iff₀ (by positivity) hp,
      pow_succ s 2, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp.le
    unfold K
    nlinarith only [h1,hs2,hs1,mul_le_mul_of_nonneg_right hs2 hx,
      mul_le_mul_of_nonneg_right (show 1 ≤ s^2 by linarith) hm]
  exact ((H.trans h2).not_gt ((div_lt_iff₀ hp).mpr (by
    rw [div_lt_iff₀ ht] at hk; linarith)))

theorem cubic_identity {T : A ≃L[ℂ] B} (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (ss : JSemisimple B) (h : Comparison T)
    {η M : ℝ} (he : 0 < η) (hm : 0 ≤ M)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ b : B, ‖b‖ ≤ 2*η → orbitBound T n b M)
    (p : B) : cross T p (secondCoeff T p) = 0 := by
  have hz : lead T p = 0 := by
    apply gauge_zero ss
    intro c hc
    apply cubic_scalar (norm_nonneg p) (norm_nonneg (secondCoeff T p)) hm he
    intro s hs
    have hs' : 0 < s := by linarith
    have hl (C : ℝ) : ∀ᶠ n : ℕ in atTop, C < (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    obtain ⟨n,hbd,hn,ht⟩ := ((step_one h he hm hb (R:=s*‖p‖) (by positivity)).and
      ((hl (2*(s*‖p‖))).and (hl (‖thirdTerm T p - lead T p‖ * s)))).exists
    have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
    apply (rescaled_cubic T h1 hi p hs' (by positivity) hn hbd c hc).trans
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ hn' hs',one_mul]
    exact ht.le
  rw [← smul_inv_smul₀ (two_ne_zero : (2:ℂ) ≠ 0) (cross T p (secondCoeff T p))]
  change (2:ℂ) • lead T p = 0
  rw [hz,smul_zero]

end Kaplansky

/-! ## Small -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

def shiftInv (x : B) : B := Ring.inverse (1+x) - 1
def stepBack (T : A ≃L[ℂ] B) (x : B) : B := back T (1+x) - 1

lemma inv_bounds (x : B) (hx : ‖x‖ ≤ 1/2) :
    ‖shiftInv x‖ ≤ 2*‖x‖ ∧ ‖shiftInv x+x‖ ≤ 2*‖x‖^2 ∧
    ‖shiftInv x+x-x*x‖ ≤ 2*‖x‖^3 := by
  let v := shiftInv x
  have hu : IsUnit (1+x) := by
    have h : rad (-x) < 1 := (rad_le_norm _).trans_lt (by rw [norm_neg]; linarith)
    simpa using norm_small_unit h
  have e : v+x = -(x*v) := by
    have h : (1+x)*(1+v) = 1 := by
      unfold v shiftInv
      rw [add_sub_cancel, Ring.mul_inverse_cancel _ hu]
    rw [add_mul,one_mul,mul_add,mul_one] at h
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = 1 + v + (x+x*v) - 1 := by abel
      _ = 0 := by rw [h,sub_self]
  have h : ‖v+x‖ ≤ ‖x‖ * ‖v‖ := by rw [e,norm_neg]; exact norm_mul_le _ _
  have hv : ‖v‖ ≤ 2*‖x‖ := by
    have h' := norm_sub_le (v+x) x
    rw [add_sub_cancel_right] at h'
    nlinarith [norm_nonneg v]
  have h2 : ‖v+x‖ ≤ 2*‖x‖^2 := h.trans (by nlinarith [norm_nonneg x])
  refine ⟨hv,h2,?_⟩
  change ‖v+x-x*x‖ ≤ _
  rw [show v+x-x*x = -(x*(v+x)) by rw [mul_add,neg_add,e,sub_eq_add_neg],norm_neg]
  exact (norm_mul_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg x)])

lemma inv_sq_error (u a : A) (K t : ℝ) (hk : 0 ≤ K) (ht : 0 ≤ t)
    (hu : ‖u‖ ≤ K*(2*t)) (ha : ‖a‖ ≤ K*t) (he : ‖u+a‖ ≤ K*(2*t^2)) :
    ‖u*u-a*a‖ ≤ 6*K^2*t^3 := by
  rw [show u*u-a*a = (u+a)*u-a*(u+a) by noncomm_ring]
  calc
    _ ≤ ‖(u+a)*u‖ + ‖a*(u+a)‖ := norm_sub_le _ _
    _ ≤ ‖u+a‖*‖u‖ + ‖a‖*‖u+a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ K*(2*t^2)*(K*(2*t)) + K*t*(K*(2*t^2)) := by gcongr
    _ = _ := by ring

lemma step_error (T : A ≃L[ℂ] B) (h1 : T 1 = 1) {K : ℝ} (hk : 0 < K)
    (ht : ∀ a, ‖T a‖ ≤ K*‖a‖) (hs : ∀ b, ‖T.symm b‖ ≤ K*‖b‖)
    (x : B) (hx : ‖x‖ ≤ 1/2) (hx' : K*(2*‖x‖) ≤ 1/2) :
    ‖stepBack T x - x + secondCoeff T x‖ ≤ (K*(16*K^3+6*K^2)+2)*‖x‖^3 := by
  let w := shiftInv x
  let u := T.symm w
  let a := T.symm x
  let v := shiftInv u
  obtain ⟨hw,hw',hw''⟩ := inv_bounds x hx
  have hu : ‖u‖ ≤ K*(2*‖x‖) := (hs w).trans (mul_le_mul_of_nonneg_left hw hk.le)
  have he : ‖u+a‖ ≤ K*(2*‖x‖^2) := by
    unfold u a
    rw [← map_add]
    exact (hs _).trans (mul_le_mul_of_nonneg_left hw' hk.le)
  have hd := inv_sq_error u a K ‖x‖ hk.le (norm_nonneg _) hu (hs x) he
  have hv : ‖v+u-u*u‖ ≤ 2*(K*(2*‖x‖))^3 :=
    (inv_bounds _ (hu.trans hx')).2.2.trans (by gcongr)
  have ev : stepBack T x = T v := by
    have hu1 : T.symm 1 = 1 := T.symm_apply_eq.mpr h1.symm
    have ez : 1+u = T.symm (Ring.inverse (1+x)) := by
      unfold u w shiftInv; rw [map_sub,hu1,add_sub_cancel]
    unfold v shiftInv
    rw [map_sub,h1,ez]; rfl
  have E : stepBack T x - x + secondCoeff T x =
      T ((v+u-u*u)+(u*u-a*a)) - (w+x-x*x) := by
    rw [ev,secondCoeff,map_add,map_sub,map_add,map_sub,show T u = w from T.apply_symm_apply _]
    unfold a; abel
  rw [E]
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ K*‖v+u-u*u+(u*u-a*a)‖ + 2*‖x‖^3 := add_le_add (ht _) hw''
    _ ≤ K*(2*(K*(2*‖x‖))^3+6*K^2*‖x‖^3) + 2*‖x‖^3 :=
      add_le_add (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hv hd)) hk.le) le_rfl
    _ = _ := by ring

end Kaplansky

/-! ## Local -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

structure LocalEst (T : A ≃L[ℂ] B) (C δ : ℝ) : Prop where
  pos : 0 < C
  dpos : 0 < δ
  bil : ∀ x y, ‖diffProd T x y‖ ≤ C*‖x‖*‖y‖
  err : ∀ x, ‖x‖ ≤ δ → ‖stepBack T x-x+secondCoeff T x‖ ≤ C*‖x‖^3
  inc : ∀ x, ‖x‖ ≤ δ → ‖stepBack T x-x‖ ≤ C*‖x‖^2

lemma local_estimates (T : A ≃L[ℂ] B) (h1 : T 1 = 1) :
    ∃ C δ, LocalEst T C δ := by
  let K := 1 + ‖T.toContinuousLinearMap‖ + ‖T.symm.toContinuousLinearMap‖
  have hk : 0 < K := by unfold K; positivity
  have ht (a) : ‖T a‖ ≤ K*‖a‖ :=
    (T.toContinuousLinearMap.le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith [norm_nonneg T.symm.toContinuousLinearMap]) (norm_nonneg _))
  have hs (b) : ‖T.symm b‖ ≤ K*‖b‖ :=
    (T.symm.toContinuousLinearMap.le_opNorm b).trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith [norm_nonneg T.toContinuousLinearMap]) (norm_nonneg _))
  let D := 1 + K^3
  let E := K*(16*K^3+6*K^2)+2
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < E := by unfold E; positivity
  have bil (x y) : ‖diffProd T x y‖ ≤ D*‖x‖*‖y‖ := by
    apply (norm_sub_le _ _).trans
    calc
      _ ≤ ‖x‖*‖y‖ + K*‖T.symm x*T.symm y‖ := add_le_add (norm_mul_le _ _) (ht _)
      _ ≤ ‖x‖*‖y‖ + K*(K*‖x‖*(K*‖y‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul (hs _) (hs _) (norm_nonneg _) (by positivity))) hk.le)
      _ = _ := by unfold D; ring
  let δ := min (1/2) (1/(4*K))
  have err (x : B) (hx : ‖x‖ ≤ δ) : ‖stepBack T x-x+secondCoeff T x‖ ≤ E*‖x‖^3 := by
    obtain ⟨hl,hr⟩ := le_min_iff.mp hx
    rw [le_div_iff₀ (by positivity)] at hr
    exact step_error T h1 hk ht hs x hl (by linarith)
  refine ⟨E+D, δ, by positivity, by unfold δ; positivity, ?_, ?_, ?_⟩
  · intro x y
    apply (bil x y).trans
    gcongr; linarith
  · intro x hx
    apply (err x hx).trans
    gcongr; linarith
  · intro x hx
    have le : ‖x‖^3 ≤ ‖x‖^2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [(le_min_iff.mp hx).1])
    have hs' : ‖secondCoeff T x‖ ≤ D*‖x‖*‖x‖ := bil x x
    have h := norm_sub_le (stepBack T x-x+secondCoeff T x) (secondCoeff T x)
    rw [add_sub_cancel_right] at h
    apply h.trans
    exact (add_le_add ((err x hx).trans (mul_le_mul_of_nonneg_left le he.le)) hs').trans
      (le_of_eq (by ring))

variable {T : A ≃L[ℂ] B} {C δ : ℝ}

lemma LocalEst.quad (h : LocalEst T C δ) (x : B) : ‖secondCoeff T x‖ ≤ C*‖x‖^2 := by
  rw [sq,← mul_assoc]; exact h.bil x x

/-- The order-four local change of the quadratic part follows by canceling
the cubic term before estimating any norms. -/
lemma LocalEst.change (h : LocalEst T C δ)
    (hc : ∀ x, cross T x (secondCoeff T x) = 0) (x : B) (hx : ‖x‖ ≤ δ) :
    ‖secondCoeff T (stepBack T x) - secondCoeff T x‖ ≤ (2*C^2+C^3)*‖x‖^4 := by
  let y := stepBack T x
  let d := y-x
  let e := d+secondCoeff T x
  have hd : ‖d‖ ≤ C*‖x‖^2 := h.inc x hx
  have he : ‖e‖ ≤ C*‖x‖^3 := h.err x hx
  have e1 : cross T x e = cross T x d := by
    have g : cross T x e = cross T x d + cross T x (secondCoeff T x) := by
      simp only [e,cross,diffProd,map_add,mul_add,add_mul]; abel
    rw [g,hc,add_zero]
  have e2 : secondCoeff T y - secondCoeff T x = cross T x e + secondCoeff T d := by
    rw [e1]
    simp only [secondCoeff,cross,diffProd,d,map_sub,mul_sub,sub_mul]; abel
  have hp := h.pos
  change ‖secondCoeff T y - secondCoeff T x‖ ≤ _
  rw [e2]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add (h.bil x e) (h.bil e x)))
    (h.quad d)).trans
  calc
    _ ≤ C*‖x‖*(C*‖x‖^3) + C*(C*‖x‖^3)*‖x‖ + C*(C*‖x‖^2)^2 := by gcongr
    _ = _ := by ring

end Kaplansky

/-! ## Orbit -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T : A ≃L[ℂ] B} {C δ : ℝ}

lemma atTop_real (C : ℝ) : ∀ᶠ n : ℕ in atTop, C < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)

lemma orbit_ind {n : ℕ} (hn : 0 < (n:ℝ)) {b : B} {η M : ℝ} (hb : ‖b‖ ≤ η)
    (I : ℕ → B → Prop) (h0 : ∀ x, (n:ℝ)*‖x‖ ≤ η → I 0 x)
    (step : ∀ k, k < n → ∀ x, I k x → I (k+1) (stepBack T x))
    (bound : ∀ k, k ≤ n → ∀ x, I k x → (n:ℝ)*‖x‖ ≤ M) :
    orbitBound T n b M := by
  intro k hk
  apply bound k hk
  induction k with
  | zero =>
    apply h0
    simp only [Function.iterate_zero_apply,add_sub_cancel_left,norm_smul,norm_inv,
      Complex.norm_natCast,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
    exact hb
  | succ k ih =>
    have H := step k hk _ (ih (Nat.le_of_succ_le hk))
    rwa [stepBack,add_sub_cancel,← Function.iterate_succ_apply' (back T)] at H

lemma increment {x y : B} {n K : ℝ} (hn : 0 < n) (h : n^2*‖y-x‖ ≤ K) :
    n*‖y‖ ≤ n*‖x‖ + K/n := by
  have H := norm_add_le x (y-x)
  rw [add_sub_cancel] at H
  have hd : n*‖y-x‖ ≤ K/n := by rw [le_div_iff₀ hn]; linarith
  linarith [mul_le_mul_of_nonneg_left H hn.le]

lemma LocalEst.small_ball (h : LocalEst T C δ) :
    ∃ η M : ℝ, 0 < η ∧ 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : B, ‖b‖ ≤ 2*η → orbitBound T n b M := by
  let r := 1/(4*C)
  have hc := h.pos
  have hd := h.dpos
  have hr : 0 < r := by unfold r; positivity
  have er : C*(2*r)^2 = r := by unfold r; field_simp; ring
  refine ⟨r/2,2*r,by positivity,by positivity,?_⟩
  filter_upwards [atTop_real (2*r/δ)] with n hn
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have bd (k : ℕ) (hk : k ≤ n) : r + k*(r/(n:ℝ)) ≤ 2*r := by
    have H : (k:ℝ) ≤ n := by exact_mod_cast hk
    have e : (n:ℝ)*(r/n) = r := by field_simp
    linarith [mul_le_mul_of_nonneg_right H (div_pos hr hn').le]
  intro b hb
  refine orbit_ind hn' hb (fun k x => (n:ℝ)*‖x‖ ≤ r+k*(r/(n:ℝ))) ?_ ?_ ?_
  · intro x hx
    push_cast; linarith
  · intro k hk x hx
    have hM := hx.trans (bd k hk.le)
    have hx' : ‖x‖ ≤ δ := by
      rw [div_lt_iff₀ hd] at hn
      apply le_of_mul_le_mul_left _ hn'; linarith
    have hu : (n:ℝ)^2*‖stepBack T x-x‖ ≤ r := by
      apply (mul_le_mul_of_nonneg_left (h.inc x hx') (sq_nonneg _)).trans
      rw [mul_left_comm,← mul_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) hc.le).trans er.le
    have hi := increment hn' hu
    push_cast; linarith
  · intro k hk x hx; exact hx.trans (bd k hk)

lemma quad_increment {x y : B} {n : ℝ} (hn : 0 < n) (h : n^3*‖y-x‖ ≤ 1) :
    n^2*‖y‖ ≤ n^2*‖x‖ + 1/n := by
  have H := norm_add_le x (y-x)
  rw [add_sub_cancel] at H
  have hd : n^2*‖y-x‖ ≤ 1/n := by rw [le_div_iff₀ hn]; linarith
  linarith [mul_le_mul_of_nonneg_left H (sq_nonneg n)]

end Kaplansky

/-! ## Backward -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T : A ≃L[ℂ] B} {C δ : ℝ}

lemma scaled_error {r t M n K : ℝ} (hn : 0 < n) (hm : n*t ≤ M) (ht : 0 ≤ t)
    (hk : 0 ≤ K) {d : ℕ} (h : r ≤ K*t^(d+1)) (hN : K*M^(d+1) < n) :
    n^d*r ≤ 1 := by
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,← pow_succ',mul_one]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [mul_left_comm,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hk).trans hN.le

lemma LocalEst.all_balls (h : LocalEst T C δ) (hcub : ∀ x, cross T x (secondCoeff T x) = 0) :
    BackwardBounds T := by
  intro η he
  let P := C*η^2+2
  let M := η+P
  let D := 2*C^2+C^3
  have hc := h.pos
  have hd := h.dpos
  have hp : 0 < P := by unfold P; positivity
  have hm : 0 < M := by unfold M; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨M,hm.le,?_⟩
  filter_upwards [atTop_real (M/δ), atTop_real (C*M^3), atTop_real (D*M^4)] with n hn h3 h4
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have ratio (k : ℕ) (hk : k ≤ n) : (k:ℝ)/n ≤ 1 :=
    (div_le_one hn').mpr (by exact_mod_cast hk)
  have bd (k : ℕ) (hk : k ≤ n) : η+k/n*P ≤ M :=
    add_le_add le_rfl (mul_le_of_le_one_left hp.le (ratio k hk))
  intro b hb
  refine orbit_ind hn' hb (fun k x => (n:ℝ)*‖x‖ ≤ η+(k:ℝ)/n*P ∧
    (n:ℝ)^2*‖secondCoeff T x‖ ≤ C*η^2+(k:ℝ)/n) ?_ ?_ ?_
  · intro x hx
    simp only [Nat.cast_zero,zero_div,zero_mul,add_zero]
    refine ⟨hx,?_⟩
    apply (mul_le_mul_of_nonneg_left (h.quad x) (sq_nonneg _)).trans
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) hc.le
  · rintro k hk x ⟨hx,hq⟩
    have hM := hx.trans (bd k hk.le)
    have hx' : ‖x‖ ≤ δ := by
      rw [div_lt_iff₀ hd] at hn
      apply le_of_mul_le_mul_left _ hn'; linarith
    have hi := scaled_error hn' hM (norm_nonneg _) hc.le (d:=2) (h.err x hx') h3
    have hj := scaled_error hn' hM (norm_nonneg _) hD.le (d:=3) (h.change hcub x hx') h4
    have hu : (n:ℝ)^2*‖stepBack T x-x‖ ≤ P := by
      have g := norm_sub_le (stepBack T x-x+secondCoeff T x) (secondCoeff T x)
      rw [add_sub_cancel_right] at g
      apply (mul_le_mul_of_nonneg_left g (sq_nonneg _)).trans
      rw [mul_add]
      unfold P
      linarith [ratio k hk.le]
    constructor
    · have h' := (increment hn' hu).trans (add_le_add hx le_rfl)
      exact h'.trans (le_of_eq (by push_cast; ring))
    · have h' := (quad_increment hn' hj).trans (add_le_add hq le_rfl)
      exact h'.trans (le_of_eq (by push_cast; ring))
  · intro k hk x hx
    exact hx.1.trans (bd k hk)

theorem backward_of_comparison (h1 : T 1 = 1) (hi : ∀ a, rad (T a) = rad a)
    (ss : JSemisimple B) (h : Comparison T) : BackwardBounds T := by
  obtain ⟨K,d,hl⟩ := local_estimates T h1
  obtain ⟨η,M,he,hm,hb⟩ := hl.small_ball
  exact hl.all_balls (cubic_identity h1 hi ss h he hm hb)

/-- The comparison estimate. Proved below in comparison_estimate. -/
def ComparisonEstimate (A B : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] : Prop :=
  JSemisimple A → JSemisimple B → ∀ T : A ≃L[ℂ] B, T 1 = 1 →
    (∀ a, spectralRadius ℂ (T a) = spectralRadius ℂ a) → Comparison T

theorem theorem11_of_comparison (H : ComparisonEstimate A B) : Theorem11 A B := by
  apply theorem11_of_orbits
  intro sa sb U h1 hi
  have c := H sa sb U h1 hi
  exact ⟨c,backward_of_comparison h1 (fun a => congrArg ENNReal.toReal (hi a)) sb c⟩

theorem kaplansky_of_comparison (H : ComparisonEstimate B B) (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) : ∀ x, T (x ^ 2) = T x ^ 2 :=
  kaplansky_of_theorem11 (theorem11_of_comparison H) T ss hs h1 hu

end Kaplansky

/-! ## Coordinates -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- E reads off the coordinates in the active algebra. All perturbation norms
are measured in the original algebra B. -/
structure View (E : B ≃L[ℂ] A) : Prop where
  unit : E 1 = 1
  iso : ∀ b, rad (E b) = rad b

def singular (E : B ≃L[ℂ] A) (x : B) : Prop := ¬ IsUnit (E x)

variable {E : B ≃L[ℂ] A}

lemma View.scal (h : View E) (z : ℂ) : E (algebraMap ℂ B z) = algebraMap ℂ A z := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h.unit,Algebra.algebraMap_eq_smul_one]

lemma View.pair (h : View E) (X Y v : B) (l : ℂ) :
    singular E (X-l • Y-v) ↔ l ∈ spectrum ℂ (E (X-l • (Y-1)-v)) := by
  rw [spectrum.mem_iff,← h.scal,← map_sub,Algebra.algebraMap_eq_smul_one,
    smul_sub,show l • (1:B)-(X-(l • Y - l • (1:B))-v) = -(X-l • Y-v) by abel,
    map_neg]
  exact not_congr ⟨fun h => h.neg,fun h => by simpa only [neg_neg] using h.neg⟩

lemma View.shift (h : View E) {x : B} {l : ℂ} (hl : l ∈ spectrum ℂ (E x)) (z : ℂ) :
    ‖l+z‖ ≤ rad (x+algebraMap ℂ B z) := by
  rw [← h.iso, map_add,h.scal]
  apply le_rad
  rw [spectrum.add_mem_iff,add_comm (E x),← add_assoc,neg_add_cancel,zero_add]
  exact hl

lemma View.max_shift (h : View E) (x : B) (z : ℂ) :
    ∃ m ∈ spectrum ℂ (E x), rad (x+algebraMap ℂ B z) ≤ ‖m+z‖ := by
  rw [← h.iso, map_add,h.scal]
  obtain ⟨m,hm,em⟩ := attain (E x+algebraMap ℂ A z)
  refine ⟨m-z,?_,by rw [sub_add_cancel,em]⟩
  have H := (spectrum.add_mem_iff (r := m-z) (s := z) (a := E x + algebraMap ℂ A z)).mp
    (by rwa [sub_add_cancel])
  rwa [add_comm (E x),← add_assoc,neg_add_cancel,zero_add] at H

def potential (n L : ℝ) (z : ℂ) : ℝ := n^2*‖z-1‖^2 - L^2*z.re

lemma tangent (n L : ℝ) (l m : ℂ) :
    potential n L m - n^2*‖m-l‖^2 - potential n L l =
      2*((n^2*(l.re-1)-L^2/2)*(m.re-l.re) + n^2*l.im*(m.im-l.im)) := by
  simp only [potential,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

lemma support_plane {C : Type*} [NormedRing C] [NormedAlgebra ℂ C] [NormOneClass C]
    [CompleteSpace C] [Nontrivial C] {F : B ≃L[ℂ] C} (h : View E) (g : View F)
    {x : B} {l : ℂ} (hl : l ∈ spectrum ℂ (F x)) (n L U : ℝ)
    (hu : ∀ m ∈ spectrum ℂ (E x), potential n L m - n^2*‖m-l‖^2 ≤ U) :
    potential n L l ≤ U := by
  by_contra! hlt
  let r := rad (E x)
  obtain ⟨k,hk⟩ := exists_gt (max 0 (r^2/(potential n L l - U)))
  obtain ⟨h0,h1⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ (by linarith)] at h1
  let z : ℂ := ⟨k*(n^2*(l.re-1)-L^2/2),k*(n^2*l.im)⟩
  obtain ⟨m,hm,hmax⟩ := h.max_shift x z
  have he := pow_le_pow_left₀ (norm_nonneg _) ((g.shift hl z).trans hmax) 2
  have hr : ‖m‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (le_rad hm) _
  have hid : ‖m+z‖^2 - ‖l+z‖^2 = ‖m‖^2 - ‖l‖^2 +
      k*(potential n L m - n^2*‖m-l‖^2 - potential n L l) := by
    rw [tangent]
    simp only [z,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  nlinarith only [hid, he, hr, h1, sq_nonneg ‖l‖, mul_le_mul_of_nonneg_left (hu m hm) h0.le]

end Kaplansky

/-! ## Transfer -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {C : Type*} [NormedRing C] [NormedAlgebra ℂ C] [NormOneClass C]
  [CompleteSpace C] [Nontrivial C] {F : B ≃L[ℂ] C} {E : B ≃L[ℂ] A}
  {n L d : ℝ} {X Y : B}

/-- Estimate (3.5) in the product with coordinates E. -/
def PairBound (E : B ≃L[ℂ] A) (X Y : B) (n L d : ℝ) : Prop :=
  ∀ l : ℂ, ∀ v : B, singular E (X-l • Y-v) → potential n L l ≤ (n*‖v‖)^2/d

lemma square_loss (e t a d : ℝ) (hd : a^2 < d) :
    (e+a*t)^2/d - t^2 ≤ e^2/(d-a^2) := by
  have hd' : 0 < d := lt_of_le_of_lt (sq_nonneg _) hd
  rw [sub_le_iff_le_add,div_le_iff₀ hd',add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,
    le_div_iff₀ (by linarith)]
  nlinarith only [sq_nonneg ((d-a^2)*t-e*a)]

theorem PairBound.transfer (h : PairBound E X Y n L d) (he : View E) (hf : View F)
    (hn : 0 < n) {a : ℝ} (ha : ‖Y-1‖ ≤ a) (hd : a^2 < d) :
    PairBound F X Y n L (d-a^2) := by
  intro l v hs
  have hl := (hf.pair X Y v l).mp hs
  apply support_plane he hf hl
  intro m hm
  let u := v + (l-m) • (Y-1)
  have hu : singular E (X-m • Y-u) := by
    rw [he.pair]
    have eq : X-m • (Y-1)-u = X-l • (Y-1)-v := by
      unfold u; rw [sub_smul]; abel
    rwa [eq]
  have hnorm : n*‖u‖ ≤ n*‖v‖+a*(n*‖m-l‖) := by
    have hu' := norm_add_le v ((l-m) • (Y-1))
    rw [norm_smul,norm_sub_rev l m] at hu'
    calc
      _ ≤ n*(‖v‖+‖m-l‖*‖Y-1‖) := mul_le_mul_of_nonneg_left hu' hn.le
      _ ≤ n*(‖v‖+‖m-l‖*a) := by gcongr
      _ = _ := by ring
  rw [← mul_pow]
  apply le_trans _ (square_loss (n*‖v‖) (n*‖m-l‖) a d hd)
  refine sub_le_sub ?_ le_rfl
  apply (h m u hu).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm _)
    ((sq_nonneg a).trans hd.le)

lemma potential_inv (n L : ℝ) {z : ℂ} (hz : z ≠ 0) :
    potential n L z = ‖z‖^2 * potential n L z⁻¹ := by
  have hh : z⁻¹-1 = (1-z)/z := by field_simp
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  unfold potential
  rw [hh,norm_div,norm_sub_rev (1:ℂ) z,Complex.inv_re,← Complex.sq_norm]
  field_simp

end Kaplansky

/-! ## Products -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

def prodE (E : B ≃L[ℂ] A) (x y : B) : B := E.symm (E x * E y)
def invE (E : B ≃L[ℂ] A) (x : B) : B := E.symm (Ring.inverse (E x))

structure Control (E : B ≃L[ℂ] A) (K : ℝ)  : Prop extends View E where
  ge : 1 ≤ K
  bound : ∀ x y, ‖prodE E x y‖ ≤ K*‖x‖*‖y‖

variable {E : B ≃L[ℂ] A} {K : ℝ} {x y : B}

lemma View.control (h : View E) : ∃ K, Control E K := by
  let S := E.symm.toContinuousLinearMap
  let U := E.toContinuousLinearMap
  refine ⟨1+‖S‖*‖U‖*‖U‖,h,by exact le_add_of_nonneg_right (by positivity),?_⟩
  intro x y
  calc
    _ ≤ ‖S‖*‖E x*E y‖ := S.le_opNorm _
    _ ≤ ‖S‖*(‖U‖*‖x‖*(‖U‖*‖y‖)) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (U.le_opNorm _)
        (U.le_opNorm _) (norm_nonneg _) (by positivity))) (norm_nonneg _)
    _ = ‖S‖*‖U‖*‖U‖*‖x‖*‖y‖ := by ring
    _ ≤ _ := by gcongr; linarith

lemma Control.mono (h : Control E K) {M : ℝ} (hm : K ≤ M) : Control E M := by
  refine ⟨h.toView,h.ge.trans hm,fun x y => (h.bound x y).trans ?_⟩
  gcongr

lemma View.small (h : View E) (hx : ‖x - 1‖ < 1) : IsUnit (E x) := by
  have H := norm_small_unit ((h.iso (1-x)).trans_lt ((rad_le_norm _).trans_lt
    (by rwa [norm_sub_rev])))
  rwa [map_sub,h.unit,sub_sub_cancel] at H

lemma View.shift_small (h : View E) (hx : ‖x‖ < 1) : IsUnit (E (1+x)) :=
  h.small (by rwa [add_sub_cancel_left])

lemma View.inv_inv (_h : View E) (hx : IsUnit (E x)) : invE E (invE E x) = x := by
  obtain ⟨u,hu⟩ := hx
  unfold invE
  rw [E.apply_symm_apply,← hu,Ring.inverse_unit,Ring.inverse_unit,_root_.inv_inv,hu,E.symm_apply_apply]

lemma Control.inv_shift (h : Control E K) {t : ℝ} (hx : ‖x-1‖ ≤ t) (ht : K*t < 1) :
    ‖invE E x - 1‖ ≤ t/(1-K*t) := by
  have hk := h.ge
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hx
  have hu := h.small (hx.trans_lt (by nlinarith))
  let v := invE E x
  have e : v-1 = -(x-1) - prodE E (x-1) (v-1) := by
    apply E.injective
    have hu' : E x * E v = 1 := by unfold v invE; rw [E.apply_symm_apply,Ring.mul_inverse_cancel _ hu]
    simp only [prodE,E.apply_symm_apply,map_sub,map_neg,h.unit,sub_mul,mul_sub,hu',
      one_mul,mul_one]; abel
  have b : ‖v-1‖ ≤ t + K*t*‖v-1‖ := by
    calc
      _ = ‖-(x-1) - prodE E (x-1) (v-1)‖ := congrArg norm e
      _ ≤ ‖-(x-1)‖ + ‖prodE E (x-1) (v-1)‖ := norm_sub_le _ _
      _ ≤ t + K*t*‖v-1‖ := by
        rw [norm_neg]
        apply add_le_add hx
        have hk0 : 0 ≤ K := by linarith
        apply (h.bound _ _).trans
        gcongr
  rw [le_div_iff₀ (by linarith)]
  change ‖v-1‖*(1-K*t) ≤ _
  linarith

lemma Control.left (h : Control E K) (x y : B) :
    ‖prodE E x y‖ ≤ (1+K*‖x-1‖)*‖y‖ := by
  have e : prodE E x y = y + prodE E (x-1) y := by
    apply E.injective
    simp [prodE,h.unit,sub_mul]
  rw [e,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (h.bound _ _))

lemma Control.right (h : Control E K) (x y : B) :
    ‖prodE E x y‖ ≤ (1+K*‖y-1‖)*‖x‖ := by
  have e : prodE E x y = x + prodE E x (y-1) := by
    apply E.injective
    simp [prodE,h.unit,mul_sub]
  rw [e,add_mul,one_mul,mul_right_comm K]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (h.bound _ _))

lemma inv_difference (E : B ≃L[ℂ] A) (hx : IsUnit (E x)) (hy : IsUnit (E y)) :
    invE E x - invE E y = -prodE E (prodE E (invE E x) (x-y)) (invE E y) := by
  apply E.injective
  simp only [prodE,invE,E.apply_symm_apply,map_neg,map_sub,mul_sub,sub_mul,
    Ring.inverse_mul_cancel _ hx, one_mul,mul_assoc,Ring.mul_inverse_cancel _ hy,mul_one]
  abel

lemma singular_inv_sub (E : B ≃L[ℂ] A) (hx : IsUnit (E x)) (hy : IsUnit (E y))
    (hs : singular E (invE E x - y)) : singular E (x-invE E y) := by
  intro hu
  apply hs
  have H := ((hy.mul hu).mul (inv_unit hx)).neg
  simp only [map_sub,invE,E.apply_symm_apply,mul_sub,sub_mul,Ring.mul_inverse_cancel _ hy,
    mul_assoc,Ring.mul_inverse_cancel _ hx,one_mul,mul_one] at H ⊢
  simpa only [neg_sub] using H

end Kaplansky

/-! ## Invert -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {E : B ≃L[ℂ] A} {K n L d H q m : ℝ} {X Y : B}

lemma inv_smul_inv (E : B ≃L[ℂ] A) (hy : IsUnit (E Y)) {l : ℂ} (hl : l ≠ 0) :
    invE E (l • invE E Y) = l⁻¹ • Y := by
  apply E.injective
  simp only [invE,E.apply_symm_apply,map_smul]
  have e : l • Ring.inverse (E Y) * (l⁻¹ • E Y) = 1 := by
    rw [smul_mul_assoc,mul_smul_comm,Ring.inverse_mul_cancel _ hy,smul_inv_smul₀ hl]
  have h : IsUnit (l • Ring.inverse (E Y)) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hl).map _).mul (inv_unit hy)
  calc
    _ = Ring.inverse (l • Ring.inverse (E Y)) * (l • Ring.inverse (E Y) * (l⁻¹ • E Y)) :=
      by rw [e,mul_one]
    _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel _ h,one_mul]

lemma Control.near (h : Control E K) {t : ℝ} (ht : K*t ≤ 1/2) {a : B}
    (ha : ‖a-1‖ ≤ t) : IsUnit (E a) ∧ ‖invE E a - 1‖ ≤ 2*t := by
  have ht0 := (norm_nonneg _).trans ha
  have hk := h.ge
  refine ⟨h.small (by nlinarith), (h.inv_shift ha (by linarith)).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right ht ht0]

lemma Control.lip (h : Control E K) {t : ℝ} (ht : K*t ≤ 1/2) {a b : B}
    (ha : ‖a-1‖ ≤ t) (hb : ‖b-1‖ ≤ t) :
    ‖invE E a - invE E b‖ ≤ (1+2*K*t)^2*‖a-b‖ := by
  obtain ⟨ua,ba⟩ := h.near ht ha
  obtain ⟨ub,bb⟩ := h.near ht hb
  have hk : 0 ≤ K := zero_le_one.trans h.ge
  rw [inv_difference E ua ub,norm_neg]
  apply (h.right _ _).trans
  calc
    _ ≤ (1+K*(2*t))*((1+K*(2*t))*‖a-b‖) := by
      have ht0 := (norm_nonneg _).trans ha
      apply mul_le_mul _ ((h.left _ _).trans _) (norm_nonneg _) (by positivity)
      · gcongr
      · gcongr
    _ = _ := by ring

/-- Each simultaneous inversion apart from the large-perturbation case. -/
theorem PairBound.invert_small (p : PairBound E X Y n L d) (h : Control E K)
    (hx : IsUnit (E X)) (hy : IsUnit (E Y)) (hn : 0 < n) (hd : 0 < d)
    {l : ℂ} {v : B} (hl : l ≠ 0) {t : ℝ} (ht : K*t ≤ 1/2)
    (hw : ‖l • invE E Y - 1‖ ≤ t) (hz : ‖l • invE E Y + v - 1‖ ≤ t)
    (hs : singular E (invE E X - l • invE E Y - v)) :
    potential n L l ≤ (‖l‖*(1+2*K*t)^2)^2 * ((n*‖v‖)^2/d) := by
  let W := l • invE E Y
  let Z := W + v
  let u := invE E Z - invE E W
  have hu : ‖u‖ ≤ (1+2*K*t)^2*‖v‖ := by
    have H := h.lip ht hz hw
    rw [add_sub_cancel_left] at H
    exact H
  have hsing : singular E (X-l⁻¹ • Y-u) := by
    have s : singular E (invE E X - Z) := by rw [show Z = W+v from rfl,← sub_sub]; exact hs
    have e : X-l⁻¹ • Y-u = X-invE E Z := by
      unfold u W
      rw [inv_smul_inv E hy hl]; abel
    rw [e]
    exact singular_inv_sub E hx (h.near ht hz).1 s
  rw [potential_inv _ _ hl]
  apply (mul_le_mul_of_nonneg_left (p _ _ hsing) (sq_nonneg _)).trans
  calc
    _ ≤ ‖l‖^2 * ((n*((1+2*K*t)^2*‖v‖))^2/d) := by gcongr
    _ = _ := by ring

end Kaplansky

/-! ## Rough -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {E : B ≃L[ℂ] A} {K n L d D q M : ℝ} {X Y : B} {l : ℂ} {v : B}

def Rough (X : B) (n D : ℝ) : Prop := ∀ v : B, n*rad (X-1+v) ≤ D+n*‖v‖

lemma Rough.localize (h : Rough X n D) (he : View E) (hn : 0 < n)
    (hy : n*‖Y-1‖ ≤ M) (hs : singular E (X-l • Y-v)) :
    n*‖l-1‖ ≤ D + M*‖l‖ + n*‖v‖ := by
  let u := -(l • (Y-1))-v
  have hm : l-1 ∈ spectrum ℂ (E (X-1+u)) := by
    rw [spectrum.mem_iff,← he.scal,← map_sub,Algebra.algebraMap_eq_smul_one,
      sub_smul,one_smul,show l • (1:B) - 1 - (X-1+u) = -(X-l • Y-v) by
        unfold u; rw [smul_sub]; abel,map_neg]
    exact fun a => hs (by simpa using a.neg)
  have he' := le_rad hm
  rw [he.iso] at he'
  apply ((mul_le_mul_of_nonneg_left he' hn.le).trans (h u)).trans
  have hu := norm_sub_le (-(l • (Y-1))) v
  rw [norm_neg,norm_smul] at hu
  linarith [mul_le_mul_of_nonneg_left hu hn.le,mul_le_mul_of_nonneg_right hy (norm_nonneg l)]

lemma norm_one_add (l : ℂ) : ‖l‖ ≤ 1+‖l-1‖ := by
  simpa only [add_sub_cancel,norm_one] using norm_add_le (1:ℂ) (l-1)

lemma re_lower (l : ℂ) : 1-‖l-1‖ ≤ l.re := by
  have h := (Complex.abs_re_le_norm (l-1))
  rw [Complex.sub_re,Complex.one_re] at h
  linarith [(abs_le.mp h).1]

lemma near_singular {e : ℝ} (hn : 2*M < n) (hp : 0 < n)
    (hm : 0 ≤ M) (hq : 2*(D+M+1) ≤ q)
    (h : n*‖l-1‖ ≤ D + M*‖l‖ + e) (he : e ≤ 1) :
    ‖l-1‖ ≤ q/n := by
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left (norm_one_add l) hm,
    mul_le_mul_of_nonneg_right hn.le (norm_nonneg (l-1))]

def cap (q L : ℝ) : ℝ := 1/(1+(8*q)^2+(8+8*q)*8*L^2)

lemma cap_pos (hq : 0 ≤ q) (L : ℝ) : 0 < cap q L := by unfold cap; positivity

lemma large_failure {e : ℝ} (hn : 2*M < n) (hp : 1 ≤ n) (hm : 0 ≤ M)
    (hD : 0 ≤ D) (hq : 2*(D+M+1) ≤ q)
    (h : n*‖l-1‖ ≤ D + M*‖l‖ + e) (he : 1/8 ≤ e) (hd : 0 < d)
    (hd' : d ≤ cap q L) : potential n L l ≤ e^2/d := by
  have hq0 : 0 ≤ q := by linarith
  have h0 : 0 < e := by linarith
  have hb : n*‖l-1‖ ≤ 8*q*e := by
    have H := mul_le_mul_of_nonneg_left (norm_one_add l) hm
    have G := mul_le_mul_of_nonneg_right hn.le (norm_nonneg (l-1))
    have F := mul_le_mul_of_nonneg_right hq h0.le
    nlinarith only [H,G,F,h,he,mul_le_mul_of_nonneg_left he (add_nonneg hD hm)]
  have hs : -l.re ≤ (8+8*q)*e := by
    linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (l-1)),re_lower l]
  have gg : -l.re ≤ ((8+8*q)*8)*e^2 := by
    apply hs.trans
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (8+8*q)*e by positivity)]
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg e) hd hd')
  unfold potential cap
  rw [div_div_eq_mul_div,div_one,← mul_pow]
  nlinarith only [pow_le_pow_left₀ (by positivity) hb 2,
    mul_le_mul_of_nonneg_left gg (sq_nonneg L),sq_nonneg e]

end Kaplansky

/-! ## PairStep -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {E : B ≃L[ℂ] A} {K n L d D q M : ℝ} {X Y : B} {l : ℂ} {v : B}

def loss (K q M : ℝ) : ℝ := 2*(q+4*K*(q+2*M+1))

lemma shrink_factor (hp : 0 < n) (hk : 0 ≤ K) (hm : 0 ≤ M) (hq : 0 ≤ q)
    (hl : ‖l-1‖ ≤ q/n) :
    (‖l‖*(1+2*K*((q+2*M+1)/n))^2)^2 ≤ Real.exp (loss K q M / n) := by
  let a := 2*K*((q+2*M+1)/n)
  have he (x : ℝ) : 1+x ≤ Real.exp x := by rw [add_comm]; exact Real.add_one_le_exp _
  have f := (norm_one_add _).trans ((add_le_add le_rfl hl).trans (he _))
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ (Real.exp (q/n)*(Real.exp a)^2)^2 := by gcongr; exact he _
    _ = _ := by
      rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1; unfold a loss; ring

lemma near_aux (hp : 0 < n) (_hm : 0 ≤ M) (hl : ‖l-1‖ ≤ q/n)
    (hq : q < n) (hy : n*‖Y-1‖ ≤ M) (hv : n*‖v‖ ≤ 1) :
    l ≠ 0 ∧ ‖l • Y - 1‖ ≤ (q+2*M+1)/n ∧ ‖l • Y + v - 1‖ ≤ (q+2*M+1)/n := by
  have h : ‖l-1‖ < 1 := hl.trans_lt ((div_lt_one hp).mpr hq)
  have hn : ‖l‖ ≤ 2 := by linarith [norm_one_add l]
  have hw : ‖l • Y - 1‖ ≤ (q+2*M)/n := by
    have e : l • Y - 1 = l • (Y-1)+(l-1) • (1:B) := by rw [smul_sub,sub_smul,one_smul]; abel
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,norm_one,mul_one,le_div_iff₀ hp]
    rw [le_div_iff₀ hp] at hl
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ n*‖Y-1‖ by positivity)]
  refine ⟨?_,hw.trans (div_le_div_of_nonneg_right (by linarith) hp.le),?_⟩
  · intro e; rw [e,zero_sub,norm_neg,norm_one] at h; exact lt_irrefl _ h
  · rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [le_div_iff₀ hp] at hw ⊢
    linarith

theorem PairBound.invert (p : PairBound E X Y n L d) (h : Control E K)
    (hx : IsUnit (E X)) (hy : IsUnit (E Y))
    (hr : Rough (invE E X) n D) (hb : n*‖invE E Y-1‖ ≤ M)
    (hp : 1 ≤ n) (hm : 0 ≤ M) (hD : 0 ≤ D)
    (hq : 2*(D+M+1) ≤ q) (hn : q < n) (ht : K*((q+2*M+1)/n) ≤ 1/2)
    (hd : 0 < d) (hd' : d ≤ cap q L) :
    PairBound E (invE E X) (invE E Y) n L (d/Real.exp (loss K q M/n)) := by
  intro l v hs
  have hk := h.ge
  have hn0 : 0 < n := by linarith
  have hq0 : 0 ≤ q := by linarith
  have H := hr.localize h.toView hn0 hb hs
  have h0 : 0 ≤ loss K q M := by
    unfold loss
    have : 0 ≤ K := by linarith
    positivity
  have ne : 1 ≤ Real.exp (loss K q M/n) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases hv : 1/8 ≤ n*‖v‖
  · exact large_failure (by linarith) hp hm hD hq H hv (by positivity)
      ((div_le_self hd.le ne).trans hd')
  have hl := near_singular (by linarith) hn0 hm hq H (by linarith)
  obtain ⟨hl',hw,hz⟩ := near_aux hn0 hm hl hn hb (v:=v) (by linarith)
  have e := p.invert_small h hx hy hn0 hd hl' ht hw hz hs
  apply e.trans
  rw [div_div_eq_mul_div, mul_comm ((n*‖v‖)^2),mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (shrink_factor hn0 (by linarith) hm hq0 hl) (by positivity)

end Kaplansky

/-! ## Schedule -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {C : Type*} [NormedRing C] [NormedAlgebra ℂ C] [NormOneClass C]
  [CompleteSpace C] [Nontrivial C] {F : B ≃L[ℂ] C} {E : B ≃L[ℂ] A}
  {K n L d D q M : ℝ} {X Y : B}

lemma PairBound.weaken (p : PairBound E X Y n L d) {b : ℝ} (hb : 0 < b) (h : b ≤ d) :
    PairBound E X Y n L b := by
  intro l v hs
  exact (p l v hs).trans (div_le_div_of_nonneg_left (sq_nonneg _) hb h)

def schedule (a c n : ℝ) (j : ℕ) := a/Real.exp (j*(c+1)/n)

lemma schedule_step {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hn : 0 < n)
    (hbig : M^2*Real.exp (2*(c+1))/a < n) {j : ℕ} (hj : (j:ℝ)+1 ≤ 2*n) :
    (M/n)^2 + schedule a c n (j+1) ≤ schedule a c n j / Real.exp (c/n) := by
  have he : (j+1:ℝ)*(c+1)/n ≤ 2*(c+1) := by
    rw [div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ c+1 by positivity)]
  have hs : a/Real.exp (2*(c+1)) ≤ schedule a c n (j+1) := by
    unfold schedule; push_cast
    exact div_le_div_of_nonneg_left ha.le (Real.exp_pos _) (Real.exp_le_exp.mpr he)
  have he' : (M/n)^2 ≤ (1/n)*schedule a c n (j+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [div_lt_iff₀ ha] at hbig
    field_simp
    linarith
  have eq : schedule a c n j / Real.exp (c/n) = Real.exp (1/n)*schedule a c n (j+1) := by
    unfold schedule
    push_cast
    rw [show a / Real.exp ((j:ℝ)*(c+1)/n) / Real.exp (c/n) = a / (Real.exp (j*(c+1)/n)*Real.exp (c/n)) by ring,← Real.exp_add,show ((j:ℝ)+1)*(c+1)/n =
        1/n + (j*(c+1)/n+c/n) by ring,Real.exp_add]
    field_simp
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  rw [eq]
  calc
    _ ≤ (1/n+1)*schedule a c n (j+1) := by rw [add_mul,one_mul]; exact add_le_add he' le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by unfold schedule; positivity)

structure Params (K n L D q M : ℝ) : Prop where
  hp : 1 ≤ n
  hm : 0 ≤ M
  hd : 0 ≤ D
  hq : 2*(D+M+1) ≤ q
  hn : q < n
  ht : K*((q+2*M+1)/n) ≤ 1/2
  hbig : M^2*Real.exp (2*(loss K q M+1))/cap q L < n

theorem pair_step (p : Params K n L D q M) (h : Control E K) (f : View F)
    (hx : IsUnit (E X)) (hy : IsUnit (E Y))
    (hr : Rough (invE E X) n D) (hb : n*‖invE E Y-1‖ ≤ M)
    {j : ℕ} (hj : (j:ℝ)+1 ≤ 2*n)
    (hpair : PairBound E X Y n L (schedule (cap q L) (loss K q M) n j)) :
    PairBound F (invE E X) (invE E Y) n L (schedule (cap q L) (loss K q M) n (j+1)) := by
  have hm := p.hm
  have hn := zero_lt_one.trans_le p.hp
  have hq : 0 ≤ q := by linarith [p.hq,p.hd]
  have hk := zero_le_one.trans h.ge
  have hc : 0 ≤ loss K q M := by unfold loss; positivity
  have ha := cap_pos hq L
  have h1 := schedule_step ha hc hn p.hbig hj
  have h2 := hpair.invert h hx hy hr hb p.hp hm p.hd p.hq p.hn p.ht
    (by unfold schedule; positivity)
    (div_le_self ha.le (Real.one_le_exp_iff.mpr (by positivity)))
  have ht : 0 < schedule (cap q L) (loss K q M) n (j+1) := by unfold schedule; positivity
  have hy' : ‖invE E Y-1‖ ≤ M/n := by rwa [le_div_iff₀ hn,mul_comm]
  exact (h2.transfer h.toView f hn hy' (by linarith)).weaken ht (by linarith)

end Kaplansky

/-! ## Ends -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {E : B ≃L[ℂ] A} {K n L d D q M R : ℝ} {X Y : B} {l : ℂ}

lemma initial_rough (hn : 0 < n) (hx : n*‖X-1‖ ≤ R) : Rough X n R := by
  intro v
  have H := (rad_le_norm _).trans (norm_add_le (X-1) v)
  linarith [mul_le_mul_of_nonneg_left H hn.le]

theorem initial_pair (he : View E) (hn : 1 ≤ n) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hx : n*‖X-1‖ ≤ R) (hy : n*‖Y-1‖ ≤ M) (hq : 2*(R+M+1) ≤ q)
    (hnq : q < n) (hL : L = R+M+1/2) (hs : L*(q/n) ≤ 1/8) :
    PairBound E X Y n L (cap q L) := by
  intro l v hv
  have hn' := zero_lt_one.trans_le hn
  have hq0 : 0 ≤ q := by linarith
  have h := (initial_rough hn' hx).localize he hn' hy hv
  have hp := cap_pos hq0 L
  by_cases hh : 1/8 ≤ n*‖v‖
  · exact large_failure (by linarith) hn hm hr hq h hh hp le_rfl
  have hl := near_singular (by linarith) hn' hm hq h (by linarith)
  have he' : M*‖l‖ ≤ M+1/8 := by
    have H := mul_le_mul_of_nonneg_left ((norm_one_add _).trans (add_le_add le_rfl hl)) hm
    have ha := mul_le_mul_of_nonneg_right (show M ≤ L by linarith)
      (show 0 ≤ q/n by positivity)
    linarith
  have hmax : n*‖l-1‖ ≤ L-1/4 := by linarith
  have hm' : 1/2 ≤ L := by linarith
  have hlow : L - 1/8 ≤ L*l.re := by
    linarith [mul_le_mul_of_nonneg_left ((sub_le_sub_left hl 1).trans (re_lower l))
      (show 0 ≤ L by linarith)]
  unfold potential
  rw [← mul_pow]
  apply le_trans _ (show 0 ≤ (n*‖v‖)^2/cap q L by positivity)
  nlinarith only [pow_le_pow_left₀ (by positivity) hmax 2,hm',
    mul_le_mul_of_nonneg_left hlow (show 0 ≤ L by linarith)]

theorem final_pair (he : View E) (h : PairBound E X Y n L d) (hr : Rough X n D)
    (hy : n*‖Y-1‖ ≤ M) (hn : 0 < n) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hq : 2*(D+M+1) ≤ q) (hnq : q < n)
    (hL : 0 ≤ L) (hs : L*(q/n) ≤ 1/8) (hl : singular E (X-l • Y)) :
    n*‖l-1‖ < L+1/2 := by
  have hls : singular E (X-l • Y-0) := by rwa [sub_zero]
  have hc := hr.localize he hn hy hls
  have ht := near_singular (by linarith) hn hm hq hc (by simp)
  have hf := h l 0 hls
  rw [potential, norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,← mul_pow] at hf
  have hl1 : l.re ≤ 1+q/n :=
    (Complex.re_le_norm _).trans ((norm_one_add l).trans (add_le_add le_rfl ht))
  have hl2 : L*l.re ≤ L+1/8 := by linarith [mul_le_mul_of_nonneg_left hl1 hL]
  by_contra! hge
  nlinarith only [pow_le_pow_left₀ (by positivity) hge 2, hf,
    mul_le_mul_of_nonneg_left hl2 hL,hL]

lemma params_eventually {K D M q L : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hq : 2*(D+M+1) ≤ q) :
    ∀ᶠ n : ℕ in atTop, Params K n L D q M ∧ L*(q/(n:ℝ)) ≤ 1/8 := by
  filter_upwards [atTop_real 1,atTop_real q,atTop_real (2*K*(q+2*M+1)),
    atTop_real (M^2*Real.exp (2*(loss K q M+1))/cap q L),atTop_real (8*L*q)] with
    n hn h1 h2 h3 h4
  have hp := zero_lt_one.trans hn
  exact ⟨⟨hn.le,hm,hd,hq,h1,by rw [← mul_div_assoc,div_le_iff₀ hp]; linarith,h3⟩,
    by rw [← mul_div_assoc,div_le_iff₀ hp]; linarith⟩

end Kaplansky

/-! ## Double -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T : A ≃L[ℂ] B} {E : B ≃L[ℂ] A} {K n L D q M : ℝ} {X Y : B}
abbrev orig (B : Type*) [NormedRing B] [NormedAlgebra ℂ B] := ContinuousLinearEquiv.refl ℂ B

lemma View.flip (v : View E) : View E.symm :=
  ⟨E.symm_apply_eq.mpr v.unit.symm,fun x => by rw [← v.iso (E.symm x),E.apply_symm_apply]⟩

lemma View.disk (v : View E) (hx : InDisk X) : InDisk (invE E X) :=
  ((hx.map E v.unit v.iso).inv).map E.symm v.flip.unit v.flip.iso

lemma orig_view (B : Type*) [NormedRing B] [NormedAlgebra ℂ B] : View (orig B) :=
  ⟨rfl,fun _ => rfl⟩

lemma invE_orig (x : B) : invE (orig B) x = Ring.inverse x := rfl
lemma double_eq (T : A ≃L[ℂ] B) (x : B) :
    doubleInv T x = invE (orig B) (invE T.symm x) := rfl
lemma back_eq (T : A ≃L[ℂ] B) (x : B) :
    back T x = invE T.symm (invE (orig B) x) := rfl

lemma intermediate (h : Control (orig B) K) (hn : 0 < n) (_hm : 0 ≤ M)
    (hbig : K*M*(M+1) < n) (hb : n*‖Y-1‖ ≤ M) :
    n*‖invE (orig B) Y-1‖ ≤ M+1 := by
  have hk := h.ge
  have hy : ‖Y-1‖ ≤ M/n := by rwa [le_div_iff₀ hn,mul_comm]
  have ht : K*(M/n) < 1 := by
    rw [← mul_div_assoc,div_lt_one hn]; nlinarith [mul_nonneg (by linarith : 0 ≤ K) (sq_nonneg M)]
  apply (mul_le_mul_of_nonneg_left (h.inv_shift hy ht) hn.le).trans
  rw [← mul_div_assoc,mul_div_cancel₀ _ hn.ne',div_le_iff₀ (by linarith)]
  field_simp
  linarith

lemma pair_double (p : Params K n L D q M) (h : Control T.symm K)
    (o : Control (orig B) K) (hx : InDisk X)
    (hr : Rough (invE T.symm X) n D) (hr' : Rough (doubleInv T X) n D)
    (hy : n*‖Y-1‖ ≤ M) (hz : n*‖invE (orig B) Y-1‖ ≤ M)
    {j : ℕ} (hj : (j:ℝ)+2 ≤ 2*n)
    (hp : PairBound T.symm X (back T Y) n L (schedule (cap q L) (loss K q M) n j)) :
    PairBound T.symm (doubleInv T X) Y n L (schedule (cap q L) (loss K q M) n (j+2)) := by
  have hn := zero_lt_one.trans_le p.hp
  have near (b : B) (e : n*‖b-1‖ ≤ M) : ‖b-1‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith [p.hq,p.hm,p.hd,p.hn]
  have uy := o.small (near Y hy)
  have uz := h.small (near _ hz)
  have uby : IsUnit (T.symm (back T Y)) := by
    rw [back_eq,invE,T.symm.apply_symm_apply]; exact inv_unit uz
  have eq : invE T.symm (back T Y) = invE (orig B) Y := h.inv_inv uz
  have h1 := pair_step p h o.toView (hx.map T.symm h.unit h.iso).unit uby hr
    (by rw [eq]; exact hz) (by linarith) hp
  rw [eq] at h1
  have h2 := pair_step p o h.toView (X := invE T.symm X)
    (h.disk hx).unit (show IsUnit (orig B (invE (orig B) Y)) from inv_unit uy)
    hr' (by rw [o.inv_inv uy]; exact hy) (by push_cast; linarith) h1
  rw [o.inv_inv uy] at h2
  exact h2

end Kaplansky

/-! ## Compare -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T : A ≃L[ℂ] B} {K n L D q M R : ℝ}

/-- The content of the forward perturbation bound (2.3) at precisely
the iterates needed for the comparison argument. -/
def ForwardBounds (T : A ≃L[ℂ] B) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ D : ℝ, R ≤ D ∧ ∀ᶠ n : ℕ in atTop,
  ∀ w : B, ‖w‖ ≤ R → ∀ k : ℕ, k ≤ n →
    let X := (doubleInv T)^[k] (1 + (n:ℂ)⁻¹ • w)
    Rough X n D ∧ (k < n → Rough (invE T.symm X) n D)

lemma comparison_from_rough (v : View T) (h : ForwardBounds T) : Comparison T := by
  intro R M hr hm
  obtain ⟨K₁,h₁⟩ := v.flip.control
  obtain ⟨K₂,h₂⟩ := (orig_view B).control
  let K := max K₁ K₂
  have t : Control T.symm K := h₁.mono (le_max_left _ _)
  have o : Control (orig B) K := h₂.mono (le_max_right _ _)
  obtain ⟨D,hD,hf⟩ := h R hr
  let L := R+M+1/2
  let q := 2*(D+(M+1)+1)
  have hd := hr.trans hD
  have hL : 0 ≤ L := by unfold L; positivity
  filter_upwards [hf,params_eventually (K:=K) (L:=L) (M:=M+1) (by linarith) hd
    (show 2*(D+(M+1)+1) ≤ q from le_rfl),atTop_real (K*M*(M+1)),atTop_real (2*R),
    eventually_gt_atTop 0] with n H hp hbig hR hN
  obtain ⟨p,hs⟩ := hp
  have hn := zero_lt_one.trans_le p.hp
  intro w b hw _ hb l hl
  let X := fun k : ℕ => (doubleInv T)^[k] (1 + (n:ℂ)⁻¹ • w)
  let Y := fun k : ℕ => (back T)^[k] (1 + (n:ℂ)⁻¹ • b)
  have hx : (n:ℝ)*‖X 0-1‖ ≤ R := by
    simp only [X,Function.iterate_zero_apply,add_sub_cancel_left,norm_smul,norm_inv,
      Complex.norm_natCast,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
    exact hw
  have hdisk (k : ℕ) : InDisk (X k) := by
    induction k with
    | zero =>
      apply disk_start
      rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_lt_iff₀ hn]; linarith
    | succ k ih =>
      unfold X
      rw [Function.iterate_succ_apply']
      exact o.disk (t.disk ih)
  have hpair (k : ℕ) (hk : k ≤ n) :
      PairBound T.symm (X k) (Y (n-k)) n L (schedule (cap q L) (loss K q (M+1)) n (2*k)) := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero,mul_zero,schedule,Nat.cast_zero,zero_mul,zero_div,
        Real.exp_zero,div_one]
      exact initial_pair t.toView p.hp hr hm hx (hb _ le_rfl)
        (by unfold q; linarith) p.hn rfl hs
    | succ k ih =>
      have hk' : k < n := hk
      have hy : (n:ℝ)*‖Y (n-(k+1))-1‖ ≤ M := hb _ (Nat.sub_le _ _)
      have hz := intermediate o hn hm hbig hy
      have prev := ih hk'.le
      have eq : Y (n-k) = back T (Y (n-(k+1))) := by
        unfold Y; rw [← Function.iterate_succ_apply' (back T),show (n-(k+1)).succ = n-k by omega]
      rw [eq] at prev
      have j : ((2*k:ℕ):ℝ)+2 ≤ 2*n := by
        have hcast : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
        push_cast; linarith
      have hnext := pair_double p t o (hdisk k) ((H w hw k hk'.le).2 hk') (by
        have hsx := (H w hw (k+1) hk).1
        rw [Function.iterate_succ_apply'] at hsx; exact hsx)
        (hy.trans (by linarith)) hz j prev
      rw [show 2*(k+1) = 2*k+2 by omega,show X (k+1) = doubleInv T (X k) from
        Function.iterate_succ_apply' _ _ _]
      exact hnext
  have hh := hpair n le_rfl
  rw [Nat.sub_self] at hh
  have hy : (n:ℝ)*‖Y 0-1‖ ≤ M+1 := (hb _ (Nat.zero_le _)).trans (by linarith)
  have hy' : ‖Y 0-1‖ ≤ (M+1)/(n:ℝ) := by rwa [le_div_iff₀ hn,mul_comm]
  have hq : 0 ≤ q := by unfold q; positivity
  have ha := cap_pos hq L
  have ht : ((M+1)/(n:ℝ))^2 < schedule (cap q L) (loss K q (M+1)) n (2*n) := by
    have e : ((M+1)/(n:ℝ))^2 < cap q L/Real.exp (2*(loss K q (M+1)+1)) := by
      have hb' := p.hbig
      rw [div_lt_iff₀ ha] at hb'
      rw [div_pow,div_lt_div_iff₀ (by positivity) (Real.exp_pos _)]
      apply hb'.trans_le
      rw [mul_comm (cap q L)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [p.hp]) ha.le
    unfold schedule
    push_cast
    rwa [show 2*(n:ℝ)*(loss K q (M+1)+1)/n = 2*(loss K q (M+1)+1) by field_simp]
  have f := hh.transfer t.toView o.toView hn hy' ht
  have e : singular (orig B) (X n-l • Y 0) := by
    intro hu
    apply hl
    change IsUnit (X n - l • Y 0) at hu
    have hneg := hu.neg
    rw [neg_sub] at hneg
    exact hneg
  have z := final_pair o.toView f (H w hw n le_rfl).1 hy hn p.hm hd p.hq p.hn hL hs e
  unfold L at z; linarith

end Kaplansky

/-! ## Ball -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]


lemma inverse_line {a v : B} {r δ : ℝ} (hd : 0 < δ) (hr : 0 ≤ r)
    (hu : ∀ t : ℂ, ‖t‖*r < δ → IsUnit (a-t • v)) :
    rad (Ring.inverse a*v) ≤ 1/δ*r := by
  have ha : IsUnit a := by simpa using hu 0 (by simpa)
  obtain ⟨z,hz,eq⟩ := attain (Ring.inverse a*v)
  by_contra! h
  rw [← eq,one_div, inv_mul_lt_iff₀ hd] at h
  have hp : 0 < ‖z‖ := by by_contra! he; nlinarith
  have hn := norm_pos_iff.mp hp
  have H := (inv_unit ha).mul (hu z⁻¹ (by rw [norm_inv,inv_mul_lt_iff₀ hp]; linarith))
  rw [mul_sub,Ring.inverse_mul_cancel _ ha,mul_smul_comm] at H
  have H' := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ B)).mul H
  rw [mul_sub,mul_one,← Algebra.smul_def,smul_inv_smul₀ hn] at H'
  exact spectrum.mem_iff.mp hz H'

/-- An alternative to contour projections. The maximum principle applied
to the perturbation times the resolvent propagates a boundary exclusion to
the entire exterior of a disk. -/
theorem boundary_ball {y : B} {a δ : ℝ} (hd : 0 < δ) (hy : rad y < a)
    {r : ℝ} (hr : 0 ≤ r) (hv : r < δ) (v : B)
    (hu : ∀ l : ℂ, ‖l‖ = a → ∀ t : ℂ, ‖t‖*r < δ → IsUnit (algebraMap ℂ B l - y - t • v)) : rad (y+v) < a := by
  have ha := (rad_nonneg y).trans_lt hy
  let s := closedBall (0:ℂ) a⁻¹
  let f := fun z : ℂ => 1-z • y
  let i := fun z : ℂ => Ring.inverse (f z)
  have uf (z) (hz : z ∈ s) : IsUnit (f z) := by
    apply norm_small_unit
    rw [rad_smul]
    have hn := mem_closedBall.mp hz
    rw [dist_zero_right] at hn
    apply (mul_le_mul_of_nonneg_right hn (rad_nonneg _)).trans_lt
    rwa [inv_mul_lt_iff₀ ha, mul_one]
  have df : Differentiable ℂ f :=
    (differentiable_const _).sub (differentiable_id.fun_smul (differentiable_const y))
  have di : DifferentiableOn ℂ i s := fun z hz =>
    (differentiableAt_inverse (𝕜 := ℂ) (uf z hz)).comp_differentiableWithinAt z
      (df.differentiableOn z hz)
  have bd (z : ℂ) (hz : z ∈ frontier s) :
      rad (i z * (z • v)) ≤ 1/δ*r := by
    have hu' := uf z (isClosed_closedBall.frontier_subset hz)
    change z ∈ frontier (closedBall (0:ℂ) a⁻¹) at hz
    rw [frontier_closedBall _ (inv_ne_zero ha.ne'),mem_sphere,dist_zero_right] at hz
    have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ inv_pos.mpr ha)
    have hez : ‖z⁻¹‖ = a := by rw [norm_inv,hz,inv_inv]
    let b := algebraMap ℂ B z⁻¹ - y
    have hb : IsUnit b := by simpa [b] using hu z⁻¹ hez 0 (by simpa)
    have bi : b = z⁻¹ • f z := by
      dsimp [b,f]
      rw [smul_sub,inv_smul_smul₀ hn,Algebra.algebraMap_eq_smul_one]
    have ui : i z = z⁻¹ • Ring.inverse b := by
      calc
        _ = Ring.inverse b * (b * i z) := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hb,one_mul]
        _ = _ := by
          have h : b * i z = z⁻¹ • (1:B) := by rw [bi,smul_mul_assoc,Ring.mul_inverse_cancel _ hu']
          rw [h,mul_smul_comm,mul_one]
    rw [ui,smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ hn]
    exact inverse_line hd hr (hu _ hez)
  obtain ⟨l,hl,e⟩ := attain (y+v)
  by_contra! h
  have hn := ha.trans_le (h.trans e.ge)
  have h0 := norm_pos_iff.mp hn
  have hz : l⁻¹ ∈ s := by
    unfold s
    rw [mem_closedBall,dist_zero_right,norm_inv]
    exact inv_anti₀ ha (h.trans e.ge)
  have h1 := rad_max (f := fun z : ℂ => i z * (z • v)) (isCompact_closedBall _ _)
    (di.mul (differentiableOn_id.fun_smul (differentiableOn_const v))) (by positivity) bd hz
  have H := (uf _ hz).mul (norm_small_unit (h1.trans_lt (by
    rw [one_div, inv_mul_lt_iff₀ hd,mul_one]; exact hv)))
  change IsUnit (f l⁻¹ * (1 - i l⁻¹ * (l⁻¹ • v))) at H
  rw [mul_sub,mul_one,← mul_assoc,show f l⁻¹ * i l⁻¹ = 1 from
    Ring.mul_inverse_cancel _ (uf _ hz),one_mul] at H
  have HH := ((isUnit_iff_ne_zero.mpr h0).map (algebraMap ℂ B)).mul H
  unfold f at HH
  rw [sub_sub,← smul_add,mul_sub,mul_one,← Algebra.smul_def,smul_inv_smul₀ h0] at HH
  exact spectrum.mem_iff.mp hl HH

end Kaplansky

/-! ## Circle -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

structure CircleData (c a : ℝ) : Prop where
  pos : 0 < a
  le : 1 ≤ c
  eq : c^2 = 1+a^2

def InCircle (x : B) (c a : ℝ) : Prop := rad (x-algebraMap ℂ B (c:ℂ)) < a

def Stable (x : B) (c a δ : ℝ) : Prop :=
  ∀ v : B, ‖v‖ < δ → InCircle (x+v) c a

variable {E : B ≃L[ℂ] A} {c a δ K : ℝ} {x : B} {z : ℂ}

lemma CircleData.bounds (h : CircleData c a) : a < c ∧ c-1 ≤ a ∧ c-1 ≤ a^2 := by
  have := h.le
  have := h.eq
  have := h.pos
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma CircleData.ne (h : CircleData c a) (hz : ‖z-c‖ ≤ a) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h.le)] at hz
  exact h.bounds.1.not_ge hz

lemma CircleData.close (h : CircleData c a) (hz : ‖z-c‖ ≤ a) : ‖z-1‖ ≤ 2*a := by
  have e := norm_sub_le (z-(c:ℂ)) (1-(c:ℂ))
  rw [sub_sub_sub_cancel_right,norm_sub_rev (1:ℂ),← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h.le)] at e
  norm_cast at e
  linarith [h.bounds.2.1]

lemma CircleData.identity (h : CircleData c a) (hn : z ≠ 0) :
    (‖z⁻¹-c‖^2 - a^2)*‖z‖^2 = ‖z-c‖^2 - a^2 := by
  rw [show z⁻¹-c = (1-(c:ℂ)*z)/z by field_simp, norm_div, div_pow, sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (z.re^2+z.im^2-1)*h.eq

lemma CircleData.boundary (h : CircleData c a) (hz : ‖z-c‖ = a) : ‖z⁻¹-c‖ = a := by
  have he := h.identity (h.ne hz.le)
  rw [hz,sub_self] at he
  have H := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr (h.ne hz.le)))
  nlinarith [norm_nonneg (z⁻¹-(c:ℂ)),h.pos]

lemma CircleData.inside (h : CircleData c a) (hz : ‖z-c‖ < a) : ‖z⁻¹-c‖ < a := by
  have he := h.identity (h.ne hz.le)
  have hl := pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have H : ‖z⁻¹-c‖^2-a^2 < 0 :=
    neg_of_mul_neg_left (he.trans_lt (by linarith)) (sq_nonneg _)
  nlinarith [h.pos]

lemma inCircle_spec : InCircle x c a ↔ ∀ z ∈ spectrum ℂ x, ‖z-c‖ < a := by
  have e (z : ℂ) : z + c ∈ spectrum ℂ x ↔ z ∈ spectrum ℂ (x-algebraMap ℂ B (c:ℂ)) := by
    rw [spectrum.add_mem_iff,sub_eq_neg_add]
  constructor
  · intro h z hz
    exact (le_rad ((e (z-c)).mp (by rwa [sub_add_cancel]))).trans_lt h
  · intro h
    unfold InCircle
    obtain ⟨z,hz,eq⟩ := attain (x-algebraMap ℂ B (c:ℂ))
    simpa only [add_sub_cancel_right, eq] using h _ ((e z).mpr hz)

lemma InCircle.unit (h : InCircle x c a) (hc : CircleData c a) : IsUnit x := by
  rw [← spectrum.zero_notMem_iff ℂ]
  exact fun hz => hc.ne ((inCircle_spec.mp h) 0 hz).le rfl

lemma InCircle.map (h : InCircle x c a) (he : View E) : InCircle (E x) c a := by
  unfold InCircle
  rw [← he.scal,← map_sub,he.iso]
  exact h

lemma InCircle.inverse (h : InCircle x c a) (hc : CircleData c a) :
    InCircle (Ring.inverse x) c a := by
  obtain ⟨u,rfl⟩ := h.unit hc
  rw [Ring.inverse_unit,inCircle_spec]
  intro z hz
  have e := hc.inside ((inCircle_spec.mp h) z⁻¹ (spectrum.inv₀_mem_iff.mpr hz))
  rwa [inv_inv] at e

end Kaplansky

/-! ## Stable -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {E : B ≃L[ℂ] A} {c a δ K t r : ℝ} {x : B}

lemma stable_of_boundary (h : View E) (hd : 0 < δ) (hx : InCircle x c a)
    (hu : ∀ l : ℂ, ‖l-c‖ = a → ∀ v : B, ‖v‖ < δ →
      IsUnit (E (algebraMap ℂ B l - x - v))) : Stable x c a δ := by
  intro v hv
  have H := hx.map h
  have he : InCircle (E x + E v) c a := by
    unfold InCircle
    rw [add_sub_right_comm]
    apply boundary_ball hd H (norm_nonneg v) hv
    intro l hl z hz
    have hh := hu (l+c) (by rwa [add_sub_cancel_right]) (z • v) (by rwa [norm_smul])
    rw [map_sub,map_sub,h.scal,map_add,map_smul] at hh
    rwa [show algebraMap ℂ A l - (E x - algebraMap ℂ A (c:ℂ)) =
        algebraMap ℂ A l + algebraMap ℂ A (c:ℂ) - E x by abel]
  rw [← map_add] at he
  simpa only [E.symm_apply_apply] using he.map h.flip

lemma View.scalar_inv (h : View E) {l : ℂ} (hl : l ≠ 0) :
    invE E (algebraMap ℂ B l) = algebraMap ℂ B l⁻¹ := by
  have e := inv_smul_inv E (Y:=1) (by rw [h.unit]; exact isUnit_one) hl
  have i : invE E 1 = 1 := by rw [invE,h.unit,Ring.inverse_one,h.flip.unit]
  rw [i] at e
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,e]

lemma Stable.center (s : Stable x c a δ) (hd : 0 < δ) : InCircle x c a := by
  simpa using s 0 (by simpa)

lemma Stable.invert (s : Stable x c a δ) (hc : CircleData c a) (h : Control E K)
    (hd : 0 < δ) (hr : 0 < r) (ht : 2*a+r ≤ t) (hk : K*t ≤ 1/2)
    (he : (1+2*K*t)^2*r ≤ δ) : Stable (invE E x) c a r := by
  have ix := (s.center hd).map h.toView
  have hi : InCircle (invE E x) c a := (ix.inverse hc).map h.flip
  apply stable_of_boundary h.toView hr hi
  intro l hl v hv
  let w := algebraMap ℂ B l
  let z := w-v
  have hw : ‖w-1‖ ≤ t := by
    have e : ‖w-1‖ = ‖l-1‖ := by
      unfold w
      rw [← map_one (algebraMap ℂ B),← map_sub,Algebra.algebraMap_eq_smul_one,
        norm_smul,norm_one,mul_one]
    rw [e]; linarith [hc.close hl.le]
  have hz : ‖z-1‖ ≤ t := by
    unfold z
    rw [sub_right_comm]
    apply (norm_sub_le _ _).trans
    unfold w
    rw [← map_one (algebraMap ℂ B),← map_sub,Algebra.algebraMap_eq_smul_one,
        norm_smul,norm_one,mul_one]
    linarith [hc.close hl.le]
  let u := invE E z - invE E w
  have hu : ‖-u‖ < δ := by
    have H := h.lip hk hz hw
    rw [show z-w = -v by unfold z; abel,norm_neg] at H
    rw [norm_neg]
    have h0 : 0 ≤ K := zero_le_one.trans h.ge
    have h1 : 0 < t := by linarith [hc.pos]
    exact H.trans_lt ((mul_lt_mul_of_pos_left hv (by positivity)).trans_le he)
  have hc' := (s (-u) hu).map h.toView
  have hnot : l⁻¹ ∉ spectrum ℂ (E (x + -u)) := fun hm =>
    (hc.boundary hl).not_lt ((inCircle_spec.mp hc') _ hm)
  have H := spectrum.notMem_iff.mp hnot
  by_contra hn
  have hs : singular E (invE E x-z) := by
    intro U
    apply hn
    have H' := U.neg
    rw [← map_neg,show -(invE E x-z) = w-invE E x-v by unfold z; abel] at H'
    exact H'
  apply singular_inv_sub E (ix.unit hc) (h.near hk hz).1 hs
  rw [← h.scal,← map_sub,show algebraMap ℂ B l⁻¹ - (x + -u) = -(x-invE E z) by
    unfold u w; rw [h.scalar_inv (hc.ne hl.le)]; abel,map_neg] at H
  simpa only [neg_neg] using H.neg

end Kaplansky

/-! ## Uniform -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {E : B ≃L[ℂ] A} {c a δ K n L C : ℝ} {x : B}

lemma InCircle.near_one (h : InCircle x c a) (hc : CircleData c a) : rad (x-1) < 2*a := by
  obtain ⟨z,hz,e⟩ := attain (x-1)
  have he : z+1 ∈ spectrum ℂ x := by
    rw [spectrum.add_mem_iff,map_one,← sub_eq_neg_add]
    exact hz
  have H := inCircle_spec.mp h _ he
  have g := norm_add_le (z+1-(c:ℂ)) ((c:ℂ)-1)
  rw [show z+1-(c:ℂ)+(c-1) = z by abel,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hc.le)] at g
  norm_cast at g
  linarith [hc.bounds.2.1]

theorem Stable.rough (s : Stable x c a δ) (hd : 0 < δ) (hc : CircleData c a)
    (hn : 0 < n) (ha : a = L/n) (hmin : 1/(n*Real.exp (2*C)) ≤ δ) :
    Rough x n (2*L+(2*L)^2*Real.exp (2*C)) := by
  have h0 := (s.center hd).near_one hc
  have g : GaugeBound (x-1) (2*a+(2*a)^2/δ) := by
    apply resolvent_gauge hd h0
    intro z hz v hv
    have e := (s v hv).near_one hc
    rw [add_sub_right_comm] at e
    rw [sub_sub]
    apply spectrum.notMem_iff.mp
    exact fun hm => (le_rad hm).not_gt (hz ▸ e)
  intro v
  have hpos := hc.pos
  have hu := g.add (by positivity) v 1 norm_one.le
  rw [mul_one] at hu
  apply (mul_le_mul_of_nonneg_left hu hn.le).trans
  calc
    _ ≤ n*(2*a+(2*a)^2/(1/(n*Real.exp (2*C))) + ‖v‖) := by gcongr
    _ = _ := by rw [ha]; field_simp

lemma stable_start (hc : CircleData c a) {R : ℝ} (hn : 0 < n) (ha : a = 2*(R+1)/n)
    (hsmall : a ≤ 1/2) (hx : n*‖x-1‖ ≤ R) : Stable x c a (1/n) := by
  intro v hv
  have hc' : ‖1 - algebraMap ℂ B (c:ℂ)‖ ≤ a^2 := by
    rw [norm_sub_rev,← map_one (algebraMap ℂ B), ← map_sub,Algebra.algebraMap_eq_smul_one,
      norm_smul,norm_one,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hc.le)]
    exact hc.bounds.2.2
  have h1 : ‖x-1‖ ≤ R/n := by rwa [le_div_iff₀ hn,mul_comm]
  have h2 : ‖x-1‖ + ‖v‖ < a/2 :=
    (add_lt_add_of_le_of_lt h1 hv).trans_eq (by rw [ha]; ring)
  unfold InCircle
  rw [show x+v-algebraMap ℂ B (c:ℂ) =
    (x-1+v) + (1-algebraMap ℂ B (c:ℂ)) by abel]
  apply (rad_le_norm _).trans_lt
  apply (norm_add_le _ _).trans_lt
  nlinarith [norm_add_le (x-1) v,hc.pos]

def width (n C : ℝ) (j : ℕ) := 1/(n*Real.exp ((j:ℝ)*C/n))

lemma width_pos (hn : 0 < n) (C : ℝ) (j : ℕ) : 0 < width n C j := by
  unfold width; positivity

lemma width_upper (hn : 0 < n) (hC : 0 ≤ C) (j : ℕ) : width n C j ≤ 1/n := by
  unfold width
  apply div_le_div_of_nonneg_left zero_le_one hn
  exact le_mul_of_one_le_right hn.le (Real.one_le_exp_iff.mpr (by positivity))

lemma width_lower (hn : 0 < n) (hC : 0 ≤ C) {j : ℕ} (hj : (j:ℝ) ≤ 2*n) :
    1/(n*Real.exp (2*C)) ≤ width n C j := by
  unfold width
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  apply mul_le_mul_of_nonneg_left _ hn.le
  rw [Real.exp_le_exp,div_le_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_right hj hC]

lemma stable_next (hc : CircleData c a) (h : Control E K)
    (hn : 0 < n) (ha : a = L/n) (hC : C = 4*K*(2*L+1))
    (ht : K*((2*L+1)/n) ≤ 1/2)
    {j : ℕ} (s : Stable x c a (width n C j)) :
    Stable (invE E x) c a (width n C (j+1)) := by
  have hk := zero_le_one.trans h.ge
  have hL : 0 < L := by
    have H := hc.pos
    rw [ha,lt_div_iff₀ hn,zero_mul] at H
    exact H
  have hp : 0 ≤ C := by rw [hC]; positivity
  apply s.invert hc h (width_pos hn _ _) (width_pos hn _ _) _ ht
  · have he : (1+2*K*((2*L+1)/n))^2 ≤ Real.exp (C/n) := by
      have hb := Real.add_one_le_exp (2*K*((2*L+1)/n))
      rw [add_comm] at hb
      apply (pow_le_pow_left₀ (by positivity) hb 2).trans
      rw [sq,← Real.exp_add,hC]
      exact le_of_eq (by congr 1; ring)
    apply (mul_le_mul_of_nonneg_right he (width_pos hn _ _).le).trans
    unfold width
    push_cast
    rw [show ((j:ℝ)+1)*C/n = (j:ℝ)*C/n+C/n by ring,Real.exp_add]
    exact le_of_eq (by field_simp)
  · rw [ha]
    apply (add_le_add le_rfl (width_upper hn hp (j+1))).trans
    exact le_of_eq (by ring)

end Kaplansky

/-! ## Finish -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- Uniform additive control at all intermediate forward iterates. -/
theorem forward_bounds {T : A ≃L[ℂ] B} (v : View T) : ForwardBounds T := by
  intro R hr
  obtain ⟨K₁,h₁⟩ := v.flip.control
  obtain ⟨K₂,h₂⟩ := (orig_view B).control
  let K := max K₁ K₂
  have t : Control T.symm K := h₁.mono (le_max_left _ _)
  have o : Control (orig B) K := h₂.mono (le_max_right _ _)
  let L := 2*(R+1)
  let C := 4*K*(2*L+1)
  have hL : 0 < L := by unfold L; positivity
  have hk := zero_le_one.trans t.ge
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨2*L+(2*L)^2*Real.exp (2*C),?_,?_⟩
  · have he : 0 ≤ (2*L)^2*Real.exp (2*C) := by positivity
    unfold L at *; linarith
  filter_upwards [atTop_real (2*L),atTop_real (2*K*(2*L+1))] with n hn hbig
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let a := L/n
  let c := Real.sqrt (1+a^2)
  have ha : 0 < a := div_pos hL hn'
  have hc : CircleData c a := by
    refine ⟨ha,?_,Real.sq_sqrt (by positivity)⟩
    exact Real.one_le_sqrt.mpr (by nlinarith)
  have hs : a ≤ 1/2 := by unfold a; rw [div_le_iff₀ hn']; linarith
  have ht : K*((2*L+1)/n) ≤ 1/2 := by rw [← mul_div_assoc,div_le_iff₀ hn']; linarith
  intro w hw
  let X := fun k : ℕ => (doubleInv T)^[k] (1 + (n:ℂ)⁻¹ • w)
  have hx : (n:ℝ)*‖X 0-1‖ ≤ R := by
    simp only [X,Function.iterate_zero_apply,add_sub_cancel_left,norm_smul,norm_inv,
      Complex.norm_natCast,← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
    exact hw
  have st (k : ℕ) : Stable (X k) c a (width n C (2*k)) := by
    induction k with
    | zero =>
      rw [show width (n:ℝ) C (2*0) = 1/n by simp [width]]
      exact stable_start hc hn' rfl hs hx
    | succ k ih =>
      have s := stable_next hc t hn' (L:=L) rfl rfl ht ih
      have u := stable_next hc o hn' (L:=L) rfl rfl ht s
      rw [show 2*(k+1) = 2*k+1+1 by omega,show X (k+1) = doubleInv T (X k) from
        Function.iterate_succ_apply' _ _ _]
      exact u
  intro k hk'
  have hcast : (k:ℝ) ≤ n := by exact_mod_cast hk'
  refine ⟨(st k).rough (width_pos hn' _ _) hc hn' rfl (width_lower hn' hC ?_),?_⟩
  · push_cast; linarith
  · intro hlt
    have H := stable_next hc t hn' (L:=L) rfl rfl ht (st k)
    apply H.rough (width_pos hn' _ _) hc hn' rfl (width_lower hn' hC _)
    have hcast' : (k:ℝ)+1 ≤ n := by exact_mod_cast hlt
    push_cast; linarith

theorem comparison_estimate : ComparisonEstimate A B := by
  intro _ _ T h1 hi
  have v : View T := ⟨h1,fun a => congrArg ENNReal.toReal (hi a)⟩
  exact comparison_from_rough v (forward_bounds v)

theorem spectral_isometry (T : A →ₗ[ℂ] B) (sa : Ring.jacobson A = ⊥)
    (sb : Ring.jacobson B = ⊥) (h1 : T 1 = 1) (hs : Function.Surjective T)
    (hi : ∀ a, spectralRadius ℂ (T a) = spectralRadius ℂ a) :
    Function.Bijective T ∧ ∀ x, T (x ^ 2) = T x ^ 2 := by
  obtain ⟨hb,hj⟩ := theorem11_of_comparison comparison_estimate sa sb T h1 hs hi
  exact ⟨hb,fun x => by rw [pow_two,pow_two, hj x]⟩

/-- Kaplansky's problem. The completeness and semisimplicity assumptions
are on the algebras. The linear map is algebraic and the source can have radical. -/
theorem kaplansky (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) : ∀ x, T (x ^ 2) = T x ^ 2 :=
  kaplansky_of_comparison comparison_estimate T ss hs h1 hu

theorem kaplansky_weighted (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    ∀ x, T (x ^ 2) = T x * Ring.inverse (T 1) * T x :=
  weighted_of_theorem11 (theorem11_of_comparison comparison_estimate) T ss hs hu

theorem spectral_inclusion (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hi : ∀ a, spectrum ℂ (T a) ⊆ spectrum ℂ a) :
    ∀ x, T (x ^ 2) = T x ^ 2 :=
  proposition52_of_theorem11 (theorem11_of_comparison comparison_estimate) ss hs h1 hi

end Kaplansky

/-! ## Corollary -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

/-- Corollary 1.2. The unit identity follows from preservation of spectra
and surjectivity. No assumption of unitality of the map is made. -/
theorem spectrum_preserver (T : A →ₗ[ℂ] B)
    (sa : Ring.jacobson A = ⊥) (sb : Ring.jacobson B = ⊥)
    (hs : Function.Surjective T) (hi : ∀ a, spectrum ℂ (T a) = spectrum ℂ a) :
    T 1 = 1 ∧ Function.Bijective T ∧ ∀ x, T (x ^ 2) = T x ^ 2 := by
  have h1 : T 1 = 1 := by
    apply sub_eq_zero.mp
    apply js_test sb
    intro b t
    obtain ⟨x,rfl⟩ := hs b
    apply rad_mono
    intro z hz
    rw [hi]
    have h : z+t ∈ spectrum ℂ (T (x+t • (1:A))) := by
      rw [spectrum.add_mem_iff,map_add,map_smul,Algebra.algebraMap_eq_smul_one,
        show -(t • (1:B)) + (T x + t • T 1) = T x + t • (T 1 - 1) by rw [smul_sub]; abel]
      exact hz
    rwa [hi,spectrum.add_mem_iff,Algebra.algebraMap_eq_smul_one,add_comm x,← add_assoc,
      neg_add_cancel,zero_add] at h
  have he (x : A) : rad (T x) = rad x :=
    le_antisymm (rad_mono (hi x).le) (rad_mono (hi x).ge)
  have hr (x : A) : spectralRadius ℂ (T x) = spectralRadius ℂ x := by
    rw [← ofReal_rad,← ofReal_rad,he]
  exact ⟨h1,spectral_isometry T sa sb h1 hs hr⟩

/-- Automatic continuity, radical containment and the weighted square law
in a single statement for maps that need not preserve the unit. -/
theorem kaplansky_normalized (T : A →ₗ[ℂ] B)
    (ss : Ring.jacobson B = ⊥) (hs : Function.Surjective T)
    (hu : ∀ x, IsUnit x → IsUnit (T x)) :
    IsUnit (T 1) ∧ Continuous T ∧ IsClosed {k : A | T k = 0} ∧
    (∀ a k : A, T k = 0 → T (a * k) = 0 ∧ T (k * a) = 0) ∧
    (∀ a ∈ Ring.jacobson A, T a = 0) ∧
    (∀ x, Ring.inverse (T 1) * T (x ^ 2) = (Ring.inverse (T 1) * T x) ^ 2) := by
  obtain ⟨u,hc,hcl,hk,hr⟩ := automatic_and_kernel T ss hs hu
  have h := normalized_input ss hs hu
  exact ⟨u,hc,hcl,hk,hr,kaplansky (normalize T) ss h.onto h.unit h.pres⟩

end Kaplansky

/-! ## Quotient -/

namespace Kaplansky
open Filter Topology Set Metric
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] [Nontrivial A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B] [Nontrivial B]

variable {T : A →ₗ[ℂ] B}

lemma Jordan.symmetrize (h : Jordan T) (x y : A) :
    T (x*y+y*x) = T x*T y + T y*T x := by
  have H := h (x+y)
  simp only [add_mul,mul_add,map_add,h x,h y] at H
  rw [map_add]
  calc
    _ = T (x*x+y*x+(x*y+y*y)) - (T x*T x + T y*T y) := by
        simp only [map_add,h x,h y]; abel
    _ = _ := by simp only [map_add,h x,h y]; rw [H]; abel

lemma Jordan.sandwich (h : Jordan T) (x y : A) :
    T (x*y*x) = T x*T y*T x := by
  apply double_cancel
  rw [← map_add,show x*y*x+x*y*x =
    (x*y+y*x)*x+x*(x*y+y*x)-(x*x*y+y*(x*x)) by noncomm_ring,
    map_sub,h.symmetrize,h.symmetrize,h.symmetrize,h x]
  noncomm_ring

lemma unit_by_two_identities {R : Type*} [Ring R] [Algebra ℂ R] (x : R) :
    IsUnit x ↔ ∃ y : R, x*y+y*x = 1+1 ∧ x*y*x = x := by
  constructor
  · intro hx
    exact ⟨Ring.inverse x,by rw [Ring.mul_inverse_cancel _ hx,Ring.inverse_mul_cancel _ hx],
      by rw [Ring.mul_inverse_cancel _ hx,one_mul]⟩
  rintro ⟨y,h,g⟩
  have l : x*x*y = x := by
    have H := congrArg (fun t => x*t) h
    change x*(x*y+y*x) = x*(1+1) at H
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,g,mul_one] at H
    exact add_right_cancel H
  have r : y*(x*x) = x := by
    have H := congrArg (fun t => t*x) h
    change (x*y+y*x)*x = (1+1)*x at H
    rw [add_mul,add_mul,g,mul_assoc,one_mul] at H
    exact add_left_cancel H
  have e : x*y = y*x := by
    calc
      _ = x*x*y*y := by rw [l]
      _ = y*(x*x)*y := by rw [r,l]
      _ = y*x := by rw [mul_assoc y (x*x) y,l]
  have hy : x*y = 1 := by
    apply smul_right_injective R (two_ne_zero : (2:ℂ) ≠ 0)
    dsimp only
    rw [two_smul,two_smul,← h,← e]
  exact ⟨⟨x,y,hy,e.symm.trans hy⟩,rfl⟩

lemma Jordan.quotient_units (h : Jordan T) (h1 : T 1 = 1) (hs : Function.Surjective T)
    (I : Ideal A) [I.IsTwoSided] (hI : ∀ a, a ∈ I ↔ T a = 0) (x : A) :
    IsUnit (T x) ↔ IsUnit (Ideal.Quotient.mk I x) := by
  have eq (a b : A) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ T a = T b := by
    rw [Ideal.Quotient.eq, hI,map_sub,sub_eq_zero]
  have eq1 (y : A) : Ideal.Quotient.mk I x * Ideal.Quotient.mk I y +
      Ideal.Quotient.mk I y * Ideal.Quotient.mk I x = 1+1 ↔ T x*T y+T y*T x = 1+1 := by
    simpa only [map_add,map_mul,map_one,h.symmetrize, h1] using
      (show Ideal.Quotient.mk I (x*y+y*x) = Ideal.Quotient.mk I (1+1) ↔
        T x*T y+T y*T x = 1+1 by rw [eq,h.symmetrize,map_add,h1])
  have eq2 (y : A) : Ideal.Quotient.mk I x * Ideal.Quotient.mk I y * Ideal.Quotient.mk I x =
      Ideal.Quotient.mk I x ↔ T x*T y*T x = T x := by
    simpa only [map_mul,h.sandwich] using eq (x*y*x) x
  rw [unit_by_two_identities,unit_by_two_identities]
  constructor
  · rintro ⟨b,hb,hb'⟩
    obtain ⟨y,rfl⟩ := hs b
    exact ⟨_,(eq1 y).mpr hb,(eq2 y).mpr hb'⟩
  · rintro ⟨b,hb,hb'⟩
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨_,(eq1 y).mp hb,(eq2 y).mp hb'⟩

theorem proposition_5_2 (T : A →ₗ[ℂ] B) (ss : Ring.jacobson B = ⊥)
    (hs : Function.Surjective T) (h1 : T 1 = 1)
    (hi : ∀ a, spectrum ℂ (T a) ⊆ spectrum ℂ a) :
    (∀ x, T (x ^ 2) = T x ^ 2) ∧
    ∃ (I : Ideal A) (_inst : I.IsTwoSided), (∀ a, a ∈ I ↔ T a = 0) ∧ IsClosed (I : Set A) ∧
      ∀ a, spectrum ℂ (T a) = spectrum ℂ (Ideal.Quotient.mk I a) := by
  have hu : PreservesUnits T := fun a ha =>
    (spectrum.zero_notMem_iff ℂ).mp (fun h => (spectrum.zero_notMem_iff ℂ).mpr ha (hi a h))
  have g : Input T := ⟨ss,hs,h1,hu⟩
  have hj := spectral_inclusion T ss hs h1 hi
  have h : Jordan T := fun x => by simpa only [pow_two] using hj x
  let I : Ideal A := {
    carrier := {k | T k = 0}
    zero_mem' := map_zero T
    add_mem' := fun {x y} hx hy => show T (x+y) = 0 by rw [map_add,hx,hy,zero_add]
    smul_mem' := fun r _ hx => (g.ideal hx r).1 }
  have two : I.IsTwoSided := ⟨fun r hx => (g.ideal hx r).2⟩
  refine ⟨hj,I,two,fun _ => Iff.rfl,isClosed_eq g.cont continuous_const,?_⟩
  intro a
  ext z
  have e := h.quotient_units h1 hs I (fun _ => Iff.rfl) (algebraMap ℂ A z - a)
  have eg : T (algebraMap ℂ A z) = algebraMap ℂ B z := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,Algebra.algebraMap_eq_smul_one]
  rw [map_sub,map_sub,eg,Ideal.Quotient.mk_algebraMap] at e
  rw [spectrum.mem_iff,spectrum.mem_iff,e]

end Kaplansky
 
end

end
