# Q484 · batch50 section6

N6-02 · ChartActualN6实际参数化调用 · CompatibleFWN6

N6-05 · ChartMarkedN6实际参数化调用 · CompatibleMarkedN6

N6-09 · N6→N7接口接合 · N7-01

## Edge E1：ChartActualN6 → CompatibleFWN6

- 直接调用：建立独立`DirectActualToFW.lean`，只导入冻结模块，禁止新增假设或弱化结论。

## Edge E2：ChartMarkedN6 → CompatibleMarkedN6

- 冻结输入：单独读取`ChartMarkedN6`声明、marked对象、共享输入ID和见证映射。

B50-N6-C · ChartActual路径接入Section · E1输出与Section参数

B50-N6-D · 冻结ChartMarkedN6 · marked声明、共享输入、见证映射

B50-N6-I · N6→N7-01直接接合
