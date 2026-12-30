module

public import Solution

/-!
Independent checks of the theorem interfaces, stated using mathlib notions.
Here the spectral radius is written directly as a supremum of real norms,
and the two-sided inverse test is written out using multiplication.
Nontriviality is derived from the norm of the unit.
-/
public section

set_option autoImplicit false
namespace StatementCheck
variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B]

private theorem nonzero (R : Type*) [NormedRing R] [NormOneClass R] : Nontrivial R :=
  ⟨1,0,by intro h; have hn := norm_one (α := R); rw [h,norm_zero] at hn; exact zero_ne_one hn⟩

private theorem radius_eq (a : A) :
    sSup {r : ℝ | ∃ z ∈ spectrum ℂ a, ‖z‖ = r} = Kaplansky.rad a := by
  let : Nontrivial A := nonzero A
  have H : IsGreatest {r : ℝ | ∃ z ∈ spectrum ℂ a, ‖z‖ = r} (Kaplansky.rad a) := by
    refine ⟨Kaplansky.attain a,?_⟩
    rintro r ⟨z,hz,rfl⟩
    exact Kaplansky.le_rad hz
  exact H.csSup_eq

theorem theorem_1_1 (T : A →ₗ[ℂ] B)
    (sa : Ring.jacobson A = ⊥) (sb : Ring.jacobson B = ⊥)
    (onto : ∀ b : B, ∃ a : A, T a = b) (unit : T 1 = 1)
    (iso : ∀ a : A, sSup {r : ℝ | ∃ z ∈ spectrum ℂ (T a), ‖z‖ = r}
                  = sSup {r : ℝ | ∃ z ∈ spectrum ℂ a, ‖z‖ = r}) :
    Function.Bijective T ∧ ∀ x : A, T (x*x) = T x * T x := by
  let : Nontrivial A := nonzero A
  let : Nontrivial B := nonzero B
  have hi (a : A) : spectralRadius ℂ (T a) = spectralRadius ℂ a := by
    rw [← Kaplansky.ofReal_rad,← Kaplansky.ofReal_rad,← radius_eq,← radius_eq,iso]
  simpa only [pow_two] using Kaplansky.spectral_isometry T sa sb unit onto hi

theorem invertibility_preserver (T : A →ₗ[ℂ] B)
    (semisimple : sInf {I : Ideal B | I.IsMaximal} = ⊥)
    (onto : ∀ b : B, ∃ a : A, T a = b) (unit : T 1 = 1)
    (pres : ∀ x : A, (∃ y : A, x*y = 1 ∧ y*x = 1) →
                     ∃ z : B, T x*z = 1 ∧ z*T x = 1) :
    ∀ x : A, T (x*x) = T x * T x := by
  let : Nontrivial A := nonzero A
  let : Nontrivial B := nonzero B
  have ss : Ring.jacobson B = ⊥ := (Ring.jacobson_eq_sInf_isMaximal B).trans semisimple
  have hu (x : A) (hx : IsUnit x) : IsUnit (T x) := by
    obtain ⟨z,hz,hz'⟩ := pres x ⟨Ring.inverse x,Ring.mul_inverse_cancel _ hx,
      Ring.inverse_mul_cancel _ hx⟩
    exact ⟨⟨T x,z,hz,hz'⟩,rfl⟩
  simpa only [pow_two] using Kaplansky.kaplansky T ss onto unit hu

end StatementCheck

end
