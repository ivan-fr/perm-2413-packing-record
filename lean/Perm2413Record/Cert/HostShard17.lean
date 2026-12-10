import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 848..900 (53 hosts). -/
private theorem h_848 : hostCertOK (hostAt 848) = true := by decide +kernel
private theorem h_849 : hostCertOK (hostAt 849) = true := by decide +kernel
private theorem h_850 : hostCertOK (hostAt 850) = true := by decide +kernel
private theorem h_851 : hostCertOK (hostAt 851) = true := by decide +kernel
private theorem h_852 : hostCertOK (hostAt 852) = true := by decide +kernel
private theorem h_853 : hostCertOK (hostAt 853) = true := by decide +kernel
private theorem h_854 : hostCertOK (hostAt 854) = true := by decide +kernel
private theorem h_855 : hostCertOK (hostAt 855) = true := by decide +kernel
private theorem h_856 : hostCertOK (hostAt 856) = true := by decide +kernel
private theorem h_857 : hostCertOK (hostAt 857) = true := by decide +kernel
private theorem h_858 : hostCertOK (hostAt 858) = true := by decide +kernel
private theorem h_859 : hostCertOK (hostAt 859) = true := by decide +kernel
private theorem h_860 : hostCertOK (hostAt 860) = true := by decide +kernel
private theorem h_861 : hostCertOK (hostAt 861) = true := by decide +kernel
private theorem h_862 : hostCertOK (hostAt 862) = true := by decide +kernel
private theorem h_863 : hostCertOK (hostAt 863) = true := by decide +kernel
private theorem h_864 : hostCertOK (hostAt 864) = true := by decide +kernel
private theorem h_865 : hostCertOK (hostAt 865) = true := by decide +kernel
private theorem h_866 : hostCertOK (hostAt 866) = true := by decide +kernel
private theorem h_867 : hostCertOK (hostAt 867) = true := by decide +kernel
private theorem h_868 : hostCertOK (hostAt 868) = true := by decide +kernel
private theorem h_869 : hostCertOK (hostAt 869) = true := by decide +kernel
private theorem h_870 : hostCertOK (hostAt 870) = true := by decide +kernel
private theorem h_871 : hostCertOK (hostAt 871) = true := by decide +kernel
private theorem h_872 : hostCertOK (hostAt 872) = true := by decide +kernel
private theorem h_873 : hostCertOK (hostAt 873) = true := by decide +kernel
private theorem h_874 : hostCertOK (hostAt 874) = true := by decide +kernel
private theorem h_875 : hostCertOK (hostAt 875) = true := by decide +kernel
private theorem h_876 : hostCertOK (hostAt 876) = true := by decide +kernel
private theorem h_877 : hostCertOK (hostAt 877) = true := by decide +kernel
private theorem h_878 : hostCertOK (hostAt 878) = true := by decide +kernel
private theorem h_879 : hostCertOK (hostAt 879) = true := by decide +kernel
private theorem h_880 : hostCertOK (hostAt 880) = true := by decide +kernel
private theorem h_881 : hostCertOK (hostAt 881) = true := by decide +kernel
private theorem h_882 : hostCertOK (hostAt 882) = true := by decide +kernel
private theorem h_883 : hostCertOK (hostAt 883) = true := by decide +kernel
private theorem h_884 : hostCertOK (hostAt 884) = true := by decide +kernel
private theorem h_885 : hostCertOK (hostAt 885) = true := by decide +kernel
private theorem h_886 : hostCertOK (hostAt 886) = true := by decide +kernel
private theorem h_887 : hostCertOK (hostAt 887) = true := by decide +kernel
private theorem h_888 : hostCertOK (hostAt 888) = true := by decide +kernel
private theorem h_889 : hostCertOK (hostAt 889) = true := by decide +kernel
private theorem h_890 : hostCertOK (hostAt 890) = true := by decide +kernel
private theorem h_891 : hostCertOK (hostAt 891) = true := by decide +kernel
private theorem h_892 : hostCertOK (hostAt 892) = true := by decide +kernel
private theorem h_893 : hostCertOK (hostAt 893) = true := by decide +kernel
private theorem h_894 : hostCertOK (hostAt 894) = true := by decide +kernel
private theorem h_895 : hostCertOK (hostAt 895) = true := by decide +kernel
private theorem h_896 : hostCertOK (hostAt 896) = true := by decide +kernel
private theorem h_897 : hostCertOK (hostAt 897) = true := by decide +kernel
private theorem h_898 : hostCertOK (hostAt 898) = true := by decide +kernel
private theorem h_899 : hostCertOK (hostAt 899) = true := by decide +kernel
private theorem h_900 : hostCertOK (hostAt 900) = true := by decide +kernel

theorem shard17_ok (i : Nat) (hlo : 848 ≤ i) (hhi : i < 901) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 848 < 53 := by omega
  have heq : i = 848 + (i - 848) := by omega
  rw [heq]
  match i - 848, hd with
  | 0, _ => exact h_848
  | 1, _ => exact h_849
  | 2, _ => exact h_850
  | 3, _ => exact h_851
  | 4, _ => exact h_852
  | 5, _ => exact h_853
  | 6, _ => exact h_854
  | 7, _ => exact h_855
  | 8, _ => exact h_856
  | 9, _ => exact h_857
  | 10, _ => exact h_858
  | 11, _ => exact h_859
  | 12, _ => exact h_860
  | 13, _ => exact h_861
  | 14, _ => exact h_862
  | 15, _ => exact h_863
  | 16, _ => exact h_864
  | 17, _ => exact h_865
  | 18, _ => exact h_866
  | 19, _ => exact h_867
  | 20, _ => exact h_868
  | 21, _ => exact h_869
  | 22, _ => exact h_870
  | 23, _ => exact h_871
  | 24, _ => exact h_872
  | 25, _ => exact h_873
  | 26, _ => exact h_874
  | 27, _ => exact h_875
  | 28, _ => exact h_876
  | 29, _ => exact h_877
  | 30, _ => exact h_878
  | 31, _ => exact h_879
  | 32, _ => exact h_880
  | 33, _ => exact h_881
  | 34, _ => exact h_882
  | 35, _ => exact h_883
  | 36, _ => exact h_884
  | 37, _ => exact h_885
  | 38, _ => exact h_886
  | 39, _ => exact h_887
  | 40, _ => exact h_888
  | 41, _ => exact h_889
  | 42, _ => exact h_890
  | 43, _ => exact h_891
  | 44, _ => exact h_892
  | 45, _ => exact h_893
  | 46, _ => exact h_894
  | 47, _ => exact h_895
  | 48, _ => exact h_896
  | 49, _ => exact h_897
  | 50, _ => exact h_898
  | 51, _ => exact h_899
  | 52, _ => exact h_900
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
