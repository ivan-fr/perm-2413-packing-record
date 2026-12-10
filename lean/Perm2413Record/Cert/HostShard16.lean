import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 795..847 (53 hosts). -/
private theorem h_795 : hostCertOK (hostAt 795) = true := by decide +kernel
private theorem h_796 : hostCertOK (hostAt 796) = true := by decide +kernel
private theorem h_797 : hostCertOK (hostAt 797) = true := by decide +kernel
private theorem h_798 : hostCertOK (hostAt 798) = true := by decide +kernel
private theorem h_799 : hostCertOK (hostAt 799) = true := by decide +kernel
private theorem h_800 : hostCertOK (hostAt 800) = true := by decide +kernel
private theorem h_801 : hostCertOK (hostAt 801) = true := by decide +kernel
private theorem h_802 : hostCertOK (hostAt 802) = true := by decide +kernel
private theorem h_803 : hostCertOK (hostAt 803) = true := by decide +kernel
private theorem h_804 : hostCertOK (hostAt 804) = true := by decide +kernel
private theorem h_805 : hostCertOK (hostAt 805) = true := by decide +kernel
private theorem h_806 : hostCertOK (hostAt 806) = true := by decide +kernel
private theorem h_807 : hostCertOK (hostAt 807) = true := by decide +kernel
private theorem h_808 : hostCertOK (hostAt 808) = true := by decide +kernel
private theorem h_809 : hostCertOK (hostAt 809) = true := by decide +kernel
private theorem h_810 : hostCertOK (hostAt 810) = true := by decide +kernel
private theorem h_811 : hostCertOK (hostAt 811) = true := by decide +kernel
private theorem h_812 : hostCertOK (hostAt 812) = true := by decide +kernel
private theorem h_813 : hostCertOK (hostAt 813) = true := by decide +kernel
private theorem h_814 : hostCertOK (hostAt 814) = true := by decide +kernel
private theorem h_815 : hostCertOK (hostAt 815) = true := by decide +kernel
private theorem h_816 : hostCertOK (hostAt 816) = true := by decide +kernel
private theorem h_817 : hostCertOK (hostAt 817) = true := by decide +kernel
private theorem h_818 : hostCertOK (hostAt 818) = true := by decide +kernel
private theorem h_819 : hostCertOK (hostAt 819) = true := by decide +kernel
private theorem h_820 : hostCertOK (hostAt 820) = true := by decide +kernel
private theorem h_821 : hostCertOK (hostAt 821) = true := by decide +kernel
private theorem h_822 : hostCertOK (hostAt 822) = true := by decide +kernel
private theorem h_823 : hostCertOK (hostAt 823) = true := by decide +kernel
private theorem h_824 : hostCertOK (hostAt 824) = true := by decide +kernel
private theorem h_825 : hostCertOK (hostAt 825) = true := by decide +kernel
private theorem h_826 : hostCertOK (hostAt 826) = true := by decide +kernel
private theorem h_827 : hostCertOK (hostAt 827) = true := by decide +kernel
private theorem h_828 : hostCertOK (hostAt 828) = true := by decide +kernel
private theorem h_829 : hostCertOK (hostAt 829) = true := by decide +kernel
private theorem h_830 : hostCertOK (hostAt 830) = true := by decide +kernel
private theorem h_831 : hostCertOK (hostAt 831) = true := by decide +kernel
private theorem h_832 : hostCertOK (hostAt 832) = true := by decide +kernel
private theorem h_833 : hostCertOK (hostAt 833) = true := by decide +kernel
private theorem h_834 : hostCertOK (hostAt 834) = true := by decide +kernel
private theorem h_835 : hostCertOK (hostAt 835) = true := by decide +kernel
private theorem h_836 : hostCertOK (hostAt 836) = true := by decide +kernel
private theorem h_837 : hostCertOK (hostAt 837) = true := by decide +kernel
private theorem h_838 : hostCertOK (hostAt 838) = true := by decide +kernel
private theorem h_839 : hostCertOK (hostAt 839) = true := by decide +kernel
private theorem h_840 : hostCertOK (hostAt 840) = true := by decide +kernel
private theorem h_841 : hostCertOK (hostAt 841) = true := by decide +kernel
private theorem h_842 : hostCertOK (hostAt 842) = true := by decide +kernel
private theorem h_843 : hostCertOK (hostAt 843) = true := by decide +kernel
private theorem h_844 : hostCertOK (hostAt 844) = true := by decide +kernel
private theorem h_845 : hostCertOK (hostAt 845) = true := by decide +kernel
private theorem h_846 : hostCertOK (hostAt 846) = true := by decide +kernel
private theorem h_847 : hostCertOK (hostAt 847) = true := by decide +kernel

theorem shard16_ok (i : Nat) (hlo : 795 ≤ i) (hhi : i < 848) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 795 < 53 := by omega
  have heq : i = 795 + (i - 795) := by omega
  rw [heq]
  match i - 795, hd with
  | 0, _ => exact h_795
  | 1, _ => exact h_796
  | 2, _ => exact h_797
  | 3, _ => exact h_798
  | 4, _ => exact h_799
  | 5, _ => exact h_800
  | 6, _ => exact h_801
  | 7, _ => exact h_802
  | 8, _ => exact h_803
  | 9, _ => exact h_804
  | 10, _ => exact h_805
  | 11, _ => exact h_806
  | 12, _ => exact h_807
  | 13, _ => exact h_808
  | 14, _ => exact h_809
  | 15, _ => exact h_810
  | 16, _ => exact h_811
  | 17, _ => exact h_812
  | 18, _ => exact h_813
  | 19, _ => exact h_814
  | 20, _ => exact h_815
  | 21, _ => exact h_816
  | 22, _ => exact h_817
  | 23, _ => exact h_818
  | 24, _ => exact h_819
  | 25, _ => exact h_820
  | 26, _ => exact h_821
  | 27, _ => exact h_822
  | 28, _ => exact h_823
  | 29, _ => exact h_824
  | 30, _ => exact h_825
  | 31, _ => exact h_826
  | 32, _ => exact h_827
  | 33, _ => exact h_828
  | 34, _ => exact h_829
  | 35, _ => exact h_830
  | 36, _ => exact h_831
  | 37, _ => exact h_832
  | 38, _ => exact h_833
  | 39, _ => exact h_834
  | 40, _ => exact h_835
  | 41, _ => exact h_836
  | 42, _ => exact h_837
  | 43, _ => exact h_838
  | 44, _ => exact h_839
  | 45, _ => exact h_840
  | 46, _ => exact h_841
  | 47, _ => exact h_842
  | 48, _ => exact h_843
  | 49, _ => exact h_844
  | 50, _ => exact h_845
  | 51, _ => exact h_846
  | 52, _ => exact h_847
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
