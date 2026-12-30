# Q484 · N51 appendix crosswalk 2026-12-28

N51.2 `rational_perimeter_of_bits` · `Conclusion.lean:18` · 同上，需核对有理化参数与下游调用 · 待核

N51.3 `perimeter_of_normalized` · `Conclusion.lean:23` · 同上，需核对归一化共同见证、端点与极限交换参数 · 待核

N51.4 `planar_of_normalized` · `Conclusion.lean:29` · 同上，需核对modular line→plane determinant argument及直接下游 · 待核

## N51共同见证冻结表

- `L=1+2*gamma`：记录`gamma`来源、等式所在文件和参数实例化。

- `selector scale`：记录selector定义、尺度参数及其与`U`的关系。

- `M`：核对`M=w-t*gamma/2+O(U)`的具体界和误差常数。

- `U`：核对`rho*U^101=o(1)`与`log D_Y=O(U^101)`的适用区间。

- 极限交换参数：逐项列出交换顺序、界、依赖引理和调用点。

3. ATG Lemma7.1，同上。

- modular line到modular plane的determinant argument，需`I=C+G+L`、`det(I-L) != 0`、秩展开和谱值矛盾。
