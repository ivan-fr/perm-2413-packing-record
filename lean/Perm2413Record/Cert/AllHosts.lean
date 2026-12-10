import Perm2413Record.Cert.OrbitCover
import Perm2413Record.Cert.HostShard01
import Perm2413Record.Cert.HostShard02
import Perm2413Record.Cert.HostShard03
import Perm2413Record.Cert.HostShard04
import Perm2413Record.Cert.HostShard05
import Perm2413Record.Cert.HostShard06
import Perm2413Record.Cert.HostShard07
import Perm2413Record.Cert.HostShard08
import Perm2413Record.Cert.HostShard09
import Perm2413Record.Cert.HostShard10
import Perm2413Record.Cert.HostShard11
import Perm2413Record.Cert.HostShard12
import Perm2413Record.Cert.HostShard13
import Perm2413Record.Cert.HostShard14
import Perm2413Record.Cert.HostShard15
import Perm2413Record.Cert.HostShard16
import Perm2413Record.Cert.HostShard17
import Perm2413Record.Cert.HostShard18
import Perm2413Record.Cert.HostShard19
import Perm2413Record.Cert.HostShard20
import Perm2413Record.Cert.HostShard21
import Perm2413Record.Cert.HostShard22
import Perm2413Record.Cert.HostShard23
import Perm2413Record.Cert.HostShard24

/-!
# Universal Order-7 Host Inequality (`∀ H : Perm 7, hostCertLHS (permToP7 H) ≤ certRHS`)

Combines `OrbitCover` (all 5,040 permutations of `S_7` rotate into `hostAt 0..1271`)
and the 24 pure-kernel shards `HostShard01..HostShard24`.
-/

namespace Perm2413Record.Cert

open Perm2413Record

theorem all_1272_hosts_ok (hi : Nat) (hhi : hi < 1272) :
    hostCertOK (hostAt hi) = true := by
  by_cases h0 : hi < 53
  · exact shard01_ok hi (by omega) h0
  by_cases h1 : hi < 106
  · exact shard02_ok hi (by omega) h1
  by_cases h2 : hi < 159
  · exact shard03_ok hi (by omega) h2
  by_cases h3 : hi < 212
  · exact shard04_ok hi (by omega) h3
  by_cases h4 : hi < 265
  · exact shard05_ok hi (by omega) h4
  by_cases h5 : hi < 318
  · exact shard06_ok hi (by omega) h5
  by_cases h6 : hi < 371
  · exact shard07_ok hi (by omega) h6
  by_cases h7 : hi < 424
  · exact shard08_ok hi (by omega) h7
  by_cases h8 : hi < 477
  · exact shard09_ok hi (by omega) h8
  by_cases h9 : hi < 530
  · exact shard10_ok hi (by omega) h9
  by_cases h10 : hi < 583
  · exact shard11_ok hi (by omega) h10
  by_cases h11 : hi < 636
  · exact shard12_ok hi (by omega) h11
  by_cases h12 : hi < 689
  · exact shard13_ok hi (by omega) h12
  by_cases h13 : hi < 742
  · exact shard14_ok hi (by omega) h13
  by_cases h14 : hi < 795
  · exact shard15_ok hi (by omega) h14
  by_cases h15 : hi < 848
  · exact shard16_ok hi (by omega) h15
  by_cases h16 : hi < 901
  · exact shard17_ok hi (by omega) h16
  by_cases h17 : hi < 954
  · exact shard18_ok hi (by omega) h17
  by_cases h18 : hi < 1007
  · exact shard19_ok hi (by omega) h18
  by_cases h19 : hi < 1060
  · exact shard20_ok hi (by omega) h19
  by_cases h20 : hi < 1113
  · exact shard21_ok hi (by omega) h20
  by_cases h21 : hi < 1166
  · exact shard22_ok hi (by omega) h21
  by_cases h22 : hi < 1219
  · exact shard23_ok hi (by omega) h22
  · exact shard24_ok hi (by omega) hhi

theorem hostCertLHS_rot90 (p : P7)
    (h4 : rot90P7 (rot90P7 (rot90P7 (rot90P7 p))) = p)
    (hc : count2413P7 (rot90P7 p) = count2413P7 p) :
    hostCertLHS (rot90P7 p) = hostCertLHS p := by
  unfold hostCertLHS
  dsimp only
  rw [h4, hc]
  omega

/-- **Universal Order-7 Certificate Theorem**: For EVERY `H : Perm 7`,
    `hostCertLHS (permToP7 H) ≤ certRHS`. -/
theorem hostCertLHS_le_certRHS (H : Perm 7) :
    hostCertLHS (permToP7 H) ≤ certRHS := by
  have hmem := perm7_mem_allPerms7Lists H
  have hall := all_5040_orbits_covered
  rw [List.all_eq_true] at hall
  have hchk := hall _ hmem
  unfold checkOneOrbit at hchk
  have hlp : listToP7 [(H.val 0).val, (H.val 1).val, (H.val 2).val, (H.val 3).val,
                       (H.val 4).val, (H.val 5).val, (H.val 6).val] = permToP7 H := rfl
  dsimp only at hchk
  rw [hlp] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  have hlt : BTree.get 13 orbitIdxTree (lehmer7 (permToP7 H)) < 1272 := hchk.1.1.1.1.1
  have h4 : rot90P7 (rot90P7 (rot90P7 (rot90P7 (permToP7 H)))) = permToP7 H := hchk.1.1.1.1.2
  have hc1 : count2413P7 (rot90P7 (permToP7 H)) = count2413P7 (permToP7 H) := hchk.1.1.1.2
  have hc2 : count2413P7 (rot90P7 (rot90P7 (permToP7 H))) = count2413P7 (permToP7 H) := hchk.1.1.2
  have hc3 : count2413P7 (rot90P7 (rot90P7 (rot90P7 (permToP7 H)))) = count2413P7 (permToP7 H) := hchk.1.2
  have horb := hchk.2
  let h := hostAt (BTree.get 13 orbitIdxTree (lehmer7 (permToP7 H)))
  have hok : hostCertLHS h ≤ certRHS := by
    have := all_1272_hosts_ok _ hlt
    unfold hostCertOK at this
    exact of_decide_eq_true this
  have heq1 : hostCertLHS (rot90P7 (permToP7 H)) = hostCertLHS (permToP7 H) :=
    hostCertLHS_rot90 (permToP7 H) h4 hc1
  have heq2 : hostCertLHS (rot90P7 (rot90P7 (permToP7 H))) = hostCertLHS (permToP7 H) := by
    rw [hostCertLHS_rot90 (rot90P7 (permToP7 H)) (congrArg rot90P7 h4) (by rw [hc2, hc1]), heq1]
  have heq3 : hostCertLHS (rot90P7 (rot90P7 (rot90P7 (permToP7 H)))) = hostCertLHS (permToP7 H) := by
    rw [hostCertLHS_rot90 (rot90P7 (rot90P7 (permToP7 H))) (congrArg rot90P7 (congrArg rot90P7 h4)) (by rw [hc3, hc2]), heq2]
  cases horb with
  | inl h012 =>
    cases h012 with
    | inl h01 =>
      cases h01 with
      | inl h0 => rw [h0]; exact hok
      | inr h1 => rw [← heq1, h1]; exact hok
    | inr h2 => rw [← heq2, h2]; exact hok
  | inr h3 => rw [← heq3, h3]; exact hok

end Perm2413Record.Cert
