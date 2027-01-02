/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.builder.parameter;

import moe.qingu.nickel.command.builder.StemNodeBuilder;
import moe.qingu.nickel.command.builder.functional.SplitNodeBuilder;
import moe.qingu.nickel.command.context.SuggestContext;
import moe.qingu.nickel.command.utils.Decorator;
import moe.qingu.nickel.command.node.parameter.ParameterNode;
import moe.qingu.nickel.command.suggestor.DirectSuggestor;
import moe.qingu.nickel.command.suggestor.SerialiseSuggestor;
import moe.qingu.nickel.command.suggestor.Suggestor;
import moe.qingu.nickel.command.argument.ArgumentTypeSource;
import moe.qingu.nickel.command.utils.OptionalMode;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.Iterator;
import java.util.List;
import java.util.Objects;
import java.util.function.*;
import java.util.stream.Stream;

/**
 * 参数节点构建器
 * @param <SOURCE> 声明至少要求的命令源
 * @param <BACKGROUND> 声明至少要求的建议背景
 * @param <PARA> 声明参数类型
 * @param <TYPE> 声明参数节点类型
 * @param <SELF> CRTP 递归自身类型
 */
public abstract class ParameterNodeBuilder<SOURCE, BACKGROUND, PARA,
        TYPE extends ParameterNode<PARA, SOURCE, BACKGROUND>,
        SELF extends ParameterNodeBuilder<SOURCE, BACKGROUND, PARA, TYPE, SELF>>
        extends StemNodeBuilder.Outer<SOURCE,BACKGROUND,TYPE, SELF>
        implements ArgumentTypeSource<PARA>{

    public static final DirectSuggestor.Static<?> USE_DEFAULT_SUGGESTOR = DirectSuggestor.of("");
    public static final ParameterNode.DefaultParser<?,Object> USE_DEFAULT_PARSER =
            (node,context) -> null;

    protected final @Nonnull String name;
    protected @Nullable String langKey;
    protected @Nullable String commentKey;
    protected @Nonnull OptionalMode optional = OptionalMode.REQUIRED;

    @Nullable
    @SuppressWarnings("unchecked")
    protected ParameterNode.DefaultParser<PARA,? super SOURCE> fallback = (ParameterNode.DefaultParser<PARA, ? super SOURCE>) USE_DEFAULT_PARSER;
    @Nullable
    @SuppressWarnings("unchecked")
    protected Suggestor<PARA,? super SOURCE,? super BACKGROUND> suggestProvider = (Suggestor<PARA,? super SOURCE, ? super BACKGROUND>) USE_DEFAULT_SUGGESTOR;
    protected @Nullable Decorator<PARA,? super SOURCE> decorator;

    public ParameterNodeBuilder(@Nonnull final String name) {
        this.name = name;
    }

    @SuppressWarnings("unchecked")
    @Nonnull
    public SELF asOptional() {
        optional = OptionalMode.OPTIONAL;
        return (SELF) this;
    }

    @SuppressWarnings("unchecked")
    @Nonnull
    public SELF asSkippable() {
        optional = OptionalMode.SKIPPABLE;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF asRequired(){
        optional = OptionalMode.REQUIRED;
        return (SELF) this;
    }

    @SuppressWarnings("unchecked")
    @Nonnull
    public SELF fallback(@Nullable final ParameterNode.DefaultParser<PARA,? super SOURCE> parser) {
        this.fallback = parser;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF fallback(@Nonnull final PARA defaultValue){
        Objects.requireNonNull(defaultValue);
        this.fallback = (node, context) -> defaultValue;
        return (SELF) this;
    }

    @SuppressWarnings("unchecked")
    @Nonnull
    public SELF suggest() {
        this.suggestProvider = (Suggestor<PARA,? super SOURCE, ? super BACKGROUND>) USE_DEFAULT_SUGGESTOR;
        return (SELF) this;
    }

    @SuppressWarnings("unchecked")
    @Nonnull
    public SELF suggest(@Nonnull final Suggestor<PARA,? super SOURCE,? super BACKGROUND> suggestProvider) {
        Objects.requireNonNull(suggestProvider);
        if(this.suggestProvider != null && this.suggestProvider != USE_DEFAULT_SUGGESTOR){
            this.suggestProvider = this.suggestProvider.with(suggestProvider);
        }else this.suggestProvider = suggestProvider;
        return (SELF) this;
    }

    @Nonnull
    public SELF suggest(@Nonnull final SerialiseSuggestor<PARA,? super SOURCE,? super BACKGROUND> suggestProvider) {
        return suggest((Suggestor<PARA, ? super SOURCE, ? super BACKGROUND>) suggestProvider);
    }

    @Nonnull
    public SELF suggest(@Nonnull final Function<? super SuggestContext<? extends SOURCE,? extends BACKGROUND>, List<PARA>> suggestProvider) {
        Objects.requireNonNull(suggestProvider);
        return suggest((input,ctx)-> suggestProvider.apply(ctx));
    }

    @Nonnull
    public SELF suggest(@Nonnull final Supplier<List<PARA>> suggestProvider) {
        Objects.requireNonNull(suggestProvider);
        return suggest((input,ctx)-> suggestProvider.get());
    }

    @Nonnull
    public SELF suggestFrom(@Nonnull final Stream<PARA> suggests) {
        Objects.requireNonNull(suggests);
        return suggest(SerialiseSuggestor.ofStream(suggests));
    }

    @Nonnull
    public SELF suggestFrom(@Nonnull final Iterable<PARA> suggests) {
        Objects.requireNonNull(suggests);
        if(suggests instanceof List) return suggest(SerialiseSuggestor.ofList((List<PARA>) suggests));
        return suggest(SerialiseSuggestor.ofIterable(suggests));
    }

    @Nonnull
    public SELF suggestFrom(@Nonnull final Iterator<PARA> suggests) {
        Objects.requireNonNull(suggests);
        return suggest(SerialiseSuggestor.ofIterator(suggests));
    }

    @SafeVarargs
    @Nonnull
    public final SELF suggestFromArray(final @Nonnull PARA... suggests) {
        Objects.requireNonNull(suggests);
        return suggest(SerialiseSuggestor.ofArray(suggests));
    }

    @Nonnull
    public SELF suggestRaw(final @Nonnull DirectSuggestor<PARA,? super SOURCE,? super BACKGROUND> suggestProvider) {
        return suggest(suggestProvider);
    }

    @Nonnull
    public SELF suggestRaw(final @Nonnull Function<? super SuggestContext<? extends SOURCE,? extends BACKGROUND>, List<String>> suggestProvider) {
        Objects.requireNonNull(suggestProvider);
        return suggestRaw((input,ctx)->suggestProvider.apply(ctx));
    }

    @Nonnull
    public SELF suggestRaw(final @Nonnull Supplier<List<String>> suggestProvider) {
        Objects.requireNonNull(suggestProvider);
        return suggestRaw((input,ctx)->suggestProvider.get());
    }

    @Nonnull
    public SELF suggestRawFrom(final @Nonnull Stream<String> suggests) {
        Objects.requireNonNull(suggests);
        return suggestRaw(DirectSuggestor.of(suggests));
    }

    @Nonnull
    public SELF suggestRawFrom(final @Nonnull Iterable<String> suggests) {
        Objects.requireNonNull(suggests);
        if(suggests instanceof List) return suggest(DirectSuggestor.of((List<String>) suggests));
        return suggestRaw(DirectSuggestor.of(suggests));
    }

    @Nonnull
    public SELF suggestRawFrom(final @Nonnull Iterator<String> suggests) {
        Objects.requireNonNull(suggests);
        return suggestRaw(DirectSuggestor.of(suggests));
    }

    @Nonnull
    public SELF suggestRawFrom(final @Nonnull String... suggests){
        Objects.requireNonNull(suggests);
        return suggest(DirectSuggestor.of(suggests));
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF translate(@Nullable final String key){
        this.langKey = key;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF comment(@Nullable final String key){
        this.commentKey = key;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF decorate(){
        this.decorator = null;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF decorate(@Nonnull final Decorator<PARA,? super SOURCE> decorator){
        Objects.requireNonNull(decorator);
        if(this.decorator == null) this.decorator = decorator;
        else this.decorator = this.decorator.andThen(decorator);
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF decorate(@Nonnull final Decorator.Simple<PARA> decorator){
        Objects.requireNonNull(decorator);
        if(this.decorator == null) this.decorator = decorator.toFull();
        else this.decorator = this.decorator.andThen(decorator);
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings({"unchecked", "deprecation"})
    public SplitNodeBuilder.Inner<SOURCE,BACKGROUND,SELF> split(){
        return new SplitNodeBuilder.Inner<>((SELF) this,
                (self, smart) -> self.bakedChildNode = smart.build());
    }

    @Nonnull
    @Override
    public TYPE build() {
        final TYPE instance = buildInstance();
        instance.validateOptionalEffect();
        instance.setDecorator(decorator);
        if(fallback != USE_DEFAULT_PARSER) instance.setDefaultParser(fallback);
        if(suggestProvider != USE_DEFAULT_SUGGESTOR) instance.setSuggestProvider(suggestProvider);
        return instance;
    }

    @Nonnull
    protected abstract TYPE buildInstance();
}
