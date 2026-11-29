import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
import CoeffBatched9088

/-! Two short dyadic-weight intervals for half-order 7552. -/
namespace Exception7552
open E1052ThickFiber (primeWeight scale wheel wheel_dvd_factorial)
open E1052ThickNonMersenne (weight)
namespace RowA
private def entry (z : ℕ) : Bool :=
  decide (z%2=0 ∨ z.gcd wheel≠1 ∨ primeWeight z * 1000000 ≤ scale*z*80)
private def block (k : ℕ) : Bool := (List.range 50).all (fun j => entry (11215+50*k+j))

private theorem checked0 : block 0 = true := by decide +kernel
private theorem checked1 : block 1 = true := by decide +kernel
private theorem checked2 : block 2 = true := by decide +kernel
private theorem checked3 : block 3 = true := by decide +kernel
private theorem checked4 : block 4 = true := by decide +kernel

private theorem checked (i : Fin 5) : block i.val = true := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4

theorem free_term {z : ℕ} (hp : z.Prime) (hz : 11215 ≤ z) :
    weight z/(z:ℚ) ≤ 80/1000000 := by
  have zp : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  have hwheel : z.gcd wheel = 1 := hp.coprime_iff_not_dvd.mpr fun hd =>
    (by omega : ¬z ≤ 2000) (hp.dvd_factorial.mp (hd.trans wheel_dvd_factorial))
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod : z%2 ≠ 0 := by omega
  by_cases hu : z < 11423
  · have hh := List.all_eq_true.mp (checked ⟨(z-11215)/50,by omega⟩)
        ((z-11215)%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change entry (11215+50*((z-11215)/50)+(z-11215)%50)=true at hh
    rw [show 11215+50*((z-11215)/50)+(z-11215)%50=z by omega] at hh
    have hn : primeWeight z*1000000 ≤ scale*z*80 := by
      simpa [entry,hmod,hwheel] using hh
    have hq : (primeWeight z : ℚ)*1000000 ≤ (scale:ℚ)*z*80 := by exact_mod_cast hn
    apply (div_le_iff₀ zp).mpr
    rw [E1052ThickNonMersenne.weight,if_pos (show z ≤ 2000000 by omega)]
    norm_num [scale] at hq ⊢
    linarith only [hq]
  · have hbound := E1052Row9088.term_middle hp (Nat.le_of_not_gt hu)
    norm_num at hbound
    exact hbound.trans (by norm_num)

end RowA
namespace RowB
private def entry (z : ℕ) : Bool :=
  decide (z%2=0 ∨ z.gcd wheel≠1 ∨ z = 25609 ∨ z = 26029 ∨ primeWeight z * 100000000 ≤ scale*z*3265)
private def block (k : ℕ) : Bool := (List.range 50).all (fun j => entry (25000+50*k+j))

private theorem checked0 : block 0 = true := by decide +kernel
private theorem checked1 : block 1 = true := by decide +kernel
private theorem checked2 : block 2 = true := by decide +kernel
private theorem checked3 : block 3 = true := by decide +kernel
private theorem checked4 : block 4 = true := by decide +kernel
private theorem checked5 : block 5 = true := by decide +kernel
private theorem checked6 : block 6 = true := by decide +kernel
private theorem checked7 : block 7 = true := by decide +kernel
private theorem checked8 : block 8 = true := by decide +kernel
private theorem checked9 : block 9 = true := by decide +kernel
private theorem checked10 : block 10 = true := by decide +kernel
private theorem checked11 : block 11 = true := by decide +kernel
private theorem checked12 : block 12 = true := by decide +kernel
private theorem checked13 : block 13 = true := by decide +kernel
private theorem checked14 : block 14 = true := by decide +kernel
private theorem checked15 : block 15 = true := by decide +kernel
private theorem checked16 : block 16 = true := by decide +kernel
private theorem checked17 : block 17 = true := by decide +kernel
private theorem checked18 : block 18 = true := by decide +kernel
private theorem checked19 : block 19 = true := by decide +kernel
private theorem checked20 : block 20 = true := by decide +kernel
private theorem checked21 : block 21 = true := by decide +kernel
private theorem checked22 : block 22 = true := by decide +kernel

private theorem checked (i : Fin 23) : block i.val = true := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22

theorem free_term {z : ℕ} (hp : z.Prime) (hz : 25000 ≤ z) (ne25609 : z ≠ 25609) (ne26029 : z ≠ 26029) :
    weight z/(z:ℚ) ≤ 3265/100000000 := by
  have zp : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  have hwheel : z.gcd wheel = 1 := hp.coprime_iff_not_dvd.mpr fun hd =>
    (by omega : ¬z ≤ 2000) (hp.dvd_factorial.mp (hd.trans wheel_dvd_factorial))
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod : z%2 ≠ 0 := by omega
  by_cases hu : z < 26139
  · have hh := List.all_eq_true.mp (checked ⟨(z-25000)/50,by omega⟩)
        ((z-25000)%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change entry (25000+50*((z-25000)/50)+(z-25000)%50)=true at hh
    rw [show 25000+50*((z-25000)/50)+(z-25000)%50=z by omega] at hh
    have hn : primeWeight z*100000000 ≤ scale*z*3265 := by
      simpa [entry,hmod,hwheel,ne25609,ne26029] using hh
    have hq : (primeWeight z : ℚ)*100000000 ≤ (scale:ℚ)*z*3265 := by exact_mod_cast hn
    apply (div_le_iff₀ zp).mpr
    rw [E1052ThickNonMersenne.weight,if_pos (show z ≤ 2000000 by omega)]
    norm_num [scale] at hq ⊢
    linarith only [hq]
  · have hbound := E1052Row9088.term_large hp (Nat.le_of_not_gt hu)
    norm_num at hbound
    exact hbound.trans (by norm_num)

end RowB
end Exception7552
#print axioms Exception7552.RowA.free_term
#print axioms Exception7552.RowB.free_term
